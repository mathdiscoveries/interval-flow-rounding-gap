/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Core Definitions (`IntervalFlowRoundingGap.Defs`)

Formal model for multi-scale quantized interval-flow accounting:
1. Simple span graphs `SpanGraph n` on period boundaries `Fin (n + 1)` containing `eFY = (0, n)`.
2. Directed and undirected walks (`DirWalk`), shortest-path distances (`dirDist`, `undirDist`),
   contracted multigraph `G / {0, n}` (`contractMap`, `contractedDist`, `IsContractedMST`),
   and spanning-tree bases (`IsFYSpanningTree`, `treePathEdges`, `treeFlowEst`, `treeCost`).
3. Unbiased unit flows, closed-box feasible flow polyhedron (bounded for connected `G`), worst-case
   error, Chebyshev center and radius, and the four minimax benchmarks (`optFree`, `optFrac`,
   `optInt`, `optTree`).
4. Greedy cumulative-prefix operator (`greedyCumAux`, `greedyPrefixEdges`, `greedyPrefixErr`).
5. Integer round-half-up quantization (`roundHalfUp`), bidirected and non-negative difference
   digraphs, total unimodularity (`IsTotallyUnimodular`), multi-scale tolerance relation `simBK`,
   and greedy clique tag partitioning (`greedyCliquePartition`, `IsClusterGraph`, `tagCompatAdj`).

Definitions in this file match `Challenge.lean` verbatim.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

open Filter Topology
open scoped ENNReal

/-! ### 1. Span Graphs and Multigraph Walks -/

/-- A simple span graph on period boundaries `Fin (n + 1)` whose edges are canonically oriented
ordered pairs `(i, j)` with `i < j` and include the full-year edge `(0, Fin.last n)`. -/
structure SpanGraph (n : ℕ) where
  edges : Finset (Fin (n + 1) × Fin (n + 1))
  src_lt_dst : ∀ e ∈ edges, e.1 < e.2
  mem_eFY : (0, Fin.last n) ∈ edges

/-- Subtype of edges of a span graph `G`. -/
abbrev SpanGraph.Edge {n : ℕ} (G : SpanGraph n) : Type :=
  {e : Fin (n + 1) × Fin (n + 1) // e ∈ G.edges}

/-- The distinguished full-year edge `(0, n)` of a span graph `G`. -/
def SpanGraph.eFY {n : ℕ} (G : SpanGraph n) : G.Edge :=
  ⟨(0, Fin.last n), G.mem_eFY⟩

/-- Subtype of non-full-year edges of a span graph `G`, preserving distinct edge identities
through quotient contraction `G / {0, n}`. -/
abbrev SpanGraph.NonFYEdge {n : ℕ} (G : SpanGraph n) : Type :=
  {e : G.Edge // e ≠ G.eFY}

/-- Directed walk in an indexed multigraph with vertices `V`, arcs `A`, and endpoints
`src dst : A → V`. -/
inductive DirWalk {V A : Type} (src dst : A → V) : V → V → Type where
  | nil (u : V) : DirWalk src dst u u
  | cons {u v w : V} (a : A) (hsrc : src a = u) (hdst : dst a = v)
      (rest : DirWalk src dst v w) : DirWalk src dst u w

/-- Sequence of arcs traversed by a directed walk, preserving multiplicity and order. -/
def DirWalk.arcs {V A : Type} {src dst : A → V} {u v : V} :
    DirWalk src dst u v → List A
  | .nil _ => []
  | .cons a _ _ rest => a :: rest.arcs

/-- Real weight of a directed walk under arc weights `w : A → ℝ`. -/
def DirWalk.weight {V A : Type} {src dst : A → V} (w : A → ℝ) {u v : V} :
    DirWalk src dst u v → ℝ
  | .nil _ => 0
  | .cons a _ _ rest => w a + rest.weight w

/-- Integer weight of a directed walk under integer arc weights `w : A → ℤ`. -/
def DirWalk.intWeight {V A : Type} {src dst : A → V} (w : A → ℤ) {u v : V} :
    DirWalk src dst u v → ℤ
  | .nil _ => 0
  | .cons a _ _ rest => w a + rest.intWeight w

/-- Existence of a strictly negative-weight directed closed walk under real weights `w`. -/
def HasNegDirCycle {V A : Type} (src dst : A → V) (w : A → ℝ) : Prop :=
  ∃ (u : V) (c : DirWalk src dst u u), c.weight w < 0

/-- Existence of a strictly negative-weight directed closed walk under integer weights `w`. -/
def HasNegIntDirCycle {V A : Type} (src dst : A → V) (w : A → ℤ) : Prop :=
  ∃ (u : V) (c : DirWalk src dst u u), c.intWeight w < 0

/-- Infimum real weight over directed walks from `u` to `v`. -/
noncomputable def dirDist {V A : Type} (src dst : A → V) (w : A → ℝ) (u v : V) : ℝ :=
  sInf {d : ℝ | ∃ p : DirWalk src dst u v, p.weight w = d}

/-- Source endpoint of an oriented traversal `(e, dir)` of an undirected multigraph edge. -/
def undirArcSrc {V E : Type} (src dst : E → V) : E × Bool → V
  | (e, true) => src e
  | (e, false) => dst e

/-- Destination endpoint of an oriented traversal `(e, dir)` of an undirected multigraph edge. -/
def undirArcDst {V E : Type} (src dst : E → V) : E × Bool → V
  | (e, true) => dst e
  | (e, false) => src e

/-- Signed unit flow induced by an undirected walk `p` in `(V, E, src, dst)`. -/
def undirWalkFlow {V E : Type} [DecidableEq E] {src dst : E → V} {u v : V} :
    DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v → E → ℝ
  | .nil _ => fun _ => 0
  | .cons (e, true) _ _ rest => fun x => (if x = e then 1 else 0) + undirWalkFlow rest x
  | .cons (e, false) _ _ rest => fun x => (if x = e then -1 else 0) + undirWalkFlow rest x

/-- Reachability from `u` to `v` using undirected edges in a finite subset `S ⊆ E`. -/
def UndirReachable {V E : Type} (src dst : E → V) (S : Finset E) (u v : V) : Prop :=
  Nonempty (DirWalk
    (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
    (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1)) u v)

/-- Connectivity of an edge subset `S ⊆ E` on vertex type `V`. -/
def UndirConnected {V E : Type} (src dst : E → V) (S : Finset E) : Prop :=
  ∀ u v : V, UndirReachable src dst S u v

/-- Shortest undirected path distance between `u` and `v` using edges in `S ⊆ E`. -/
noncomputable def undirDistOn {V E : Type} (src dst : E → V) (w : E → ℝ) (S : Finset E)
    (u v : V) : ℝ :=
  dirDist
    (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
    (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1))
    (fun a => w a.1.1) u v

/-- Undirected connectivity of a span graph `G`. -/
def SpanGraph.IsConnected {n : ℕ} (G : SpanGraph n) : Prop :=
  UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) Finset.univ

/-- Reachability in `G \ {eFY}`. -/
def SpanGraph.ReachableWithoutFY {n : ℕ} (G : SpanGraph n) (u v : Fin (n + 1)) : Prop :=
  UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    (Finset.univ.erase G.eFY) u v

/-- Connectivity of `G \ {eFY}`. For connected `G` it holds iff `eFY` is not a bridge of `G`. -/
def SpanGraph.IsConnectedWithoutFY {n : ℕ} (G : SpanGraph n) : Prop :=
  UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    (Finset.univ.erase G.eFY)

/-- Shortest undirected `ε`-weighted distance in `G`. -/
noncomputable def undirDist {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ)
    (u v : Fin (n + 1)) : ℝ :=
  undirDistOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε Finset.univ u v

/-- Shortest undirected `ε`-weighted distance in `G \ {eFY}`. -/
noncomputable def undirDistWithoutFY {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ)
    (u v : Fin (n + 1)) : ℝ :=
  undirDistOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε
    (Finset.univ.erase G.eFY) u v

/-! ### 2. Contracted Multigraph `G / {0, n}` and Spanning-Tree Bases -/

/-- Quotient vertex map `π : Fin (n + 1) → Fin n` identifying `0` and `Fin.last n` as `0`. -/
def contractMap {n : ℕ} (hn : 0 < n) (v : Fin (n + 1)) : Fin n :=
  if h : v.val < n then ⟨v.val, h⟩ else ⟨0, hn⟩

/-- Source endpoint in the contracted multigraph `G' = G / {0, n}`. -/
def contractedSrc {n : ℕ} (G : SpanGraph n) (hn : 0 < n) (e : G.NonFYEdge) : Fin n :=
  contractMap hn e.1.1.1

/-- Destination endpoint in the contracted multigraph `G' = G / {0, n}`. -/
def contractedDst {n : ℕ} (G : SpanGraph n) (hn : 0 < n) (e : G.NonFYEdge) : Fin n :=
  contractMap hn e.1.1.2

/-- Shortest undirected `ε`-weighted distance in the contracted multigraph `G' = G / {0, n}`. -/
noncomputable def contractedDist {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (u v : Fin n) : ℝ :=
  undirDistOn (contractedSrc G hn) (contractedDst G hn) (fun e => ε e.1) Finset.univ u v

/-- A spanning tree `T'` of the contracted multigraph `G' = G / {0, n}` (connected on `n`
vertices with `n - 1` edges). -/
def IsContractedSpanningTree {n : ℕ} (G : SpanGraph n) (hn : 0 < n)
    (T' : Finset G.NonFYEdge) : Prop :=
  UndirConnected (contractedSrc G hn) (contractedDst G hn) T' ∧ T'.card + 1 = n

/-- A minimum spanning tree `T'` of the contracted multigraph `G' = G / {0, n}` under `ε|_{E'}`. -/
def IsContractedMST {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (T' : Finset G.NonFYEdge) : Prop :=
  IsContractedSpanningTree G hn T' ∧
    ∀ S' : Finset G.NonFYEdge, IsContractedSpanningTree G hn S' →
      (∑ e ∈ T', ε e.1) ≤ ∑ e ∈ S', ε e.1

/-- Lifting a contracted edge set `T' ⊆ E'` to `T' ∪ {eFY} ⊆ E`. -/
def liftContractedTree {n : ℕ} (G : SpanGraph n) (T' : Finset G.NonFYEdge) : Finset G.Edge :=
  insert G.eFY (T'.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Maximum contracted adjacent-boundary distance `δ_max(G, ε)`. -/
noncomputable def deltaMax {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => contractedDist G ε hn (contractMap hn r.castSucc) (contractMap hn r.succ))

/-- Average contracted adjacent-boundary distance `δ_avg(G, ε)`. -/
noncomputable def deltaAvg {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  (∑ r : Fin n, contractedDist G ε hn (contractMap hn r.castSucc) (contractMap hn r.succ)) /
    (n : ℝ)

/-- Spanning tree `T ∈ T_FY(G)` of `G` containing `eFY` (connected on `n + 1` vertices with
`n` edges). -/
def IsFYSpanningTree {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge) : Prop :=
  G.eFY ∈ T ∧
    UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T ∧
    T.card = n

/-- Edges on the unique simple path between `u` and `v` in a spanning tree `T`: an edge `e ∈ T`
lies on the path iff deleting `e` disconnects `u` from `v`. -/
noncomputable def treePathEdges {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge)
    (u v : Fin (n + 1)) : Finset G.Edge :=
  open Classical in
  T.filter fun e =>
    ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u v

/-- Canonical signed unit integer flow along the unique simple path from `u` to `v` in a
spanning tree `T`. -/
noncomputable def treeFlow {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge)
    (u v : Fin (n + 1)) (e : G.Edge) : ℤ :=
  open Classical in
  if e ∈ T ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u e.1.1 ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) v e.1.2 then
    1
  else if e ∈ T ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u e.1.2 ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) v e.1.1 then
    -1
  else
    0

/-- Canonical integer conserved estimator `α^T` induced by a spanning tree `T ∈ T_FY(G)`. -/
noncomputable def treeFlowEst {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge) (r : Fin n) :
    G.Edge → ℤ :=
  treeFlow G T r.castSucc r.succ

/-- Worst-period path weight `max_r ∑_{e ∈ P_r(T)} ε_e` of a spanning tree `T`. -/
noncomputable def treeCost {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (T : Finset G.Edge) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => ∑ e ∈ treePathEdges G T r.castSucc r.succ, ε e)

/-! ### 3. Flows, Closed-Box Consistency, Estimators, and Minimax Optima -/

/-- Root-normalized cumulative potential `P_v(q) = ∑_{k < v} q_k` for real atomic flows. -/
def cumPotential {n : ℕ} (q : Fin n → ℝ) (v : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if k.val < v.val then q k else 0

/-- True span sum `x_{(i,j)}(q) = P_j(q) - P_i(q)` for real atomic flows. -/
def spanVal {n : ℕ} (q : Fin n → ℝ) (e : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  cumPotential q e.2 - cumPotential q e.1

/-- Root-normalized cumulative potential for integer atomic flows. -/
def intCumPotential {n : ℕ} (q : Fin n → ℤ) (v : Fin (n + 1)) : ℤ :=
  ∑ k : Fin n, if k.val < v.val then q k else 0

/-- True integer span sum `x_{(i,j)}(q) = P_j(q) - P_i(q)`. -/
def intSpanVal {n : ℕ} (q : Fin n → ℤ) (e : Fin (n + 1) × Fin (n + 1)) : ℤ :=
  intCumPotential q e.2 - intCumPotential q e.1

/-- Closed-box feasible flow polyhedron `P(y, ε)`, which is bounded when `G` is connected. -/
def FeasibleFlowPolytope {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (y : G.Edge → ℝ) :
    Set (Fin n → ℝ) :=
  {q | ∀ e : G.Edge, |spanVal q e.1 - y e| ≤ ε e}

/-- Set of `ε`-consistent reported vectors `Y(G, ε)`. -/
def ConsistentObs {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) : Set (G.Edge → ℝ) :=
  {y | (FeasibleFlowPolytope G ε y).Nonempty}

/-- Linear disaggregation estimator `qHat(y) = ∑_e α_e y_e`. -/
def linEst {n : ℕ} {G : SpanGraph n} (α : G.Edge → ℝ) (y : G.Edge → ℝ) : ℝ :=
  ∑ e : G.Edge, α e * y e

/-- Unbiasedness of a linear estimator `α` for atomic period `r`. -/
def IsUnbiased {n : ℕ} (G : SpanGraph n) (r : Fin n) (α : G.Edge → ℝ) : Prop :=
  ∀ q : Fin n → ℝ, linEst α (fun e => spanVal q e.1) = q r

/-- Unit flow from `u` to `v` in an indexed multigraph `(V, E, src, dst)`. -/
def IsUnitFlowOn {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (u v : V) (α : E → ℝ) : Prop :=
  ∀ w : V,
    (∑ e : E, if src e = w then α e else 0) -
    (∑ e : E, if dst e = w then α e else 0) =
    (if w = u then (1 : ℝ) else 0) - (if w = v then 1 else 0)

/-- Unit flow from `u` to `v` in a span graph `G`. -/
def IsUnitFlow {n : ℕ} (G : SpanGraph n) (u v : Fin (n + 1)) (α : G.Edge → ℝ) : Prop :=
  IsUnitFlowOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) u v α

/-- Weighted cost `‖α‖_{1,ε} = ∑_e ε_e |α_e|`, a seminorm for `ε ≥ 0` and a norm for `ε > 0`. -/
def weightedL1 {n : ℕ} {G : SpanGraph n} (ε : G.Edge → ℝ) (α : G.Edge → ℝ) : ℝ :=
  ∑ e : G.Edge, ε e * |α e|

/-- Worst-case closed-box rounding error in `ℝ≥0∞`. Unbounded absolute errors `|qHat y - q r|` give
`⊤`. An estimator with unbounded values can still have a finite error. -/
noncomputable def worstCaseErr {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (r : Fin n)
    (qHat : (G.Edge → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (y : G.Edge → ℝ) (_ : y ∈ ConsistentObs G ε)
    (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y),
    ENNReal.ofReal |qHat y - q r|

/-- Exact full-year conservation of a linear estimator tuple `α = (α^(1), ..., α^(n))`. -/
def IsConservedLin {n : ℕ} (G : SpanGraph n) (α : Fin n → G.Edge → ℝ) : Prop :=
  ∀ y : G.Edge → ℝ, (∑ r : Fin n, linEst (α r) y) = y G.eFY

/-- Feasible (unbiased and full-year conserved) real linear estimator tuple. -/
def IsFeasibleFrac {n : ℕ} (G : SpanGraph n) (α : Fin n → G.Edge → ℝ) : Prop :=
  (∀ r : Fin n, IsUnbiased G r (α r)) ∧ IsConservedLin G α

/-- Feasible (unbiased and full-year conserved) integer linear estimator tuple. -/
def IsFeasibleInt {n : ℕ} (G : SpanGraph n) (β : Fin n → G.Edge → ℤ) : Prop :=
  IsFeasibleFrac G (fun r e => (β r e : ℝ))

/-- Maximum weighted row cost `max_r ‖α^(r)‖_{1,ε}` of a linear estimator tuple. For unbiased rows
and `ε ≥ 0` it is the largest worst-case error of a row. -/
def maxRowErr {n : ℕ} {G : SpanGraph n} (hn : 0 < n) (ε : G.Edge → ℝ)
    (α : Fin n → G.Edge → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun r : Fin n => weightedL1 ε (α r))

/-- Unconstrained minimax benchmark `OPT_free(G, ε)`. -/
noncomputable def optFree {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => sInf {c : ℝ | ∃ α : G.Edge → ℝ, IsUnbiased G r α ∧ weightedL1 ε α = c})

/-- Conserved fractional minimax benchmark `OPT_frac(G, ε)`. -/
noncomputable def optFrac {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  sInf {c : ℝ | ∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧ maxRowErr hn ε α = c}

/-- Conserved integer minimax benchmark `OPT_int(G, ε)`. -/
noncomputable def optInt {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  sInf {c : ℝ | ∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
    maxRowErr hn ε (fun r e => (β r e : ℝ)) = c}

/-- Spanning-tree minimax benchmark `OPT_tree(G, ε)`. -/
noncomputable def optTree {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ :=
  sInf {c : ℝ | ∃ T : Finset G.Edge, IsFYSpanningTree G T ∧ treeCost G ε hn T = c}

/-- Source endpoint in the bidirected digraph `G^↔` (`inl e`: `i → j`, `inr e`: `j → i`). -/
def bidirSrc {n : ℕ} (G : SpanGraph n) : G.Edge ⊕ G.Edge → Fin (n + 1)
  | Sum.inl e => e.1.1
  | Sum.inr e => e.1.2

/-- Destination endpoint in the bidirected digraph `G^↔`. -/
def bidirDst {n : ℕ} (G : SpanGraph n) : G.Edge ⊕ G.Edge → Fin (n + 1)
  | Sum.inl e => e.1.2
  | Sum.inr e => e.1.1

/-- Arc weights of the Simple Temporal Network difference digraph `D(y, ε)`. -/
def bidirWeight {n : ℕ} {G : SpanGraph n} (ε y : G.Edge → ℝ) : G.Edge ⊕ G.Edge → ℝ
  | Sum.inl e => ε e + y e
  | Sum.inr e => ε e - y e

/-- Scalar Chebyshev-center estimator for period `r` from `D(y, ε)`. -/
noncomputable def chebEst {n : ℕ} (G : SpanGraph n) (ε y : G.Edge → ℝ) (r : Fin n) : ℝ :=
  (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ -
    dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc) / 2

/-- Pointwise Chebyshev error radius `R*(r; y)` from `D(y, ε)`. -/
noncomputable def chebRadius {n : ℕ} (G : SpanGraph n) (ε y : G.Edge → ℝ) (r : Fin n) : ℝ :=
  (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ +
    dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc) / 2

/-- Weight function extending fixed non-FY weights `ε₀` by full-year weight `M`. -/
def withFYWeight {n : ℕ} (G : SpanGraph n) (ε₀ : G.NonFYEdge → ℝ) (M : ℝ) : G.Edge → ℝ :=
  fun e => if h : e = G.eFY then M else ε₀ ⟨e, h⟩

/-! ### 4. Canonical Graph Families and Witnesses (Theorems 4–8) -/

/-- The 5-edge unicyclic quarterly span graph separating `OPT_int = 6 < 7 = OPT_tree`. -/
def unicyclicFiveEdgeGraph : SpanGraph 4 where
  edges := {(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl

/-- Weights `(1, 2, 5, 1, 1)` on `unicyclicFiveEdgeGraph`. -/
def unicyclicFiveEdgeEps (e : unicyclicFiveEdgeGraph.Edge) : ℝ :=
  if e.1 = (0, 2) then 1
  else if e.1 = (0, 3) then 2
  else if e.1 = (0, 4) then 5
  else 1

/-- The `(n + 1)`-cycle span graph `C_{n+1}` with atomic edges `(r, r+1)` and `(0, n)`. -/
def cycleSpanGraph (n : ℕ) (hn : 2 ≤ n) : SpanGraph n where
  edges := insert (0, Fin.last n) (Finset.univ.image fun r : Fin n => (r.castSucc, r.succ))
  src_lt_dst := fun _ he =>
    (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
      (fun h => let ⟨_, _, hr⟩ := Finset.mem_image.mp h; hr ▸ Fin.castSucc_lt_succ)
  mem_eFY := Finset.mem_insert_self _ _

/-- The `r`-th atomic edge `(r, r + 1)` of `cycleSpanGraph n hn`. -/
def cycleAtomicEdge (n : ℕ) (hn : 2 ≤ n) (r : Fin n) : (cycleSpanGraph n hn).Edge :=
  ⟨(r.castSucc, r.succ),
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩

/-- Cycle weights assigning `M` to `eFY` and `1` to every atomic edge. -/
def cycleWeights (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (e : (cycleSpanGraph n hn).Edge) : ℝ :=
  if e = (cycleSpanGraph n hn).eFY then M else 1

/-- Cycle weights `M` on `eFY` and `0` on every atomic edge. They are nonnegative for `M ≥ 0`. -/
def cycleZeroAtomicWeights (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (e : (cycleSpanGraph n hn).Edge) : ℝ :=
  if e = (cycleSpanGraph n hn).eFY then M else 0

/-- Equal-split estimator `α^(r) = 1_{e_r} + (1/n)(1_{eFY} - ∑_s 1_{e_s})` on `C_{n+1}`. With unit
atomic widths and full-year width `M > 0` it is the unique optimum among unbiased conserved linear
estimators. -/
noncomputable def cycleEqualSplit (n : ℕ) (hn : 2 ≤ n) (r : Fin n)
    (e : (cycleSpanGraph n hn).Edge) : ℝ :=
  if e = (cycleSpanGraph n hn).eFY then (1 : ℝ) / (n : ℝ)
  else if e.1 = (r.castSucc, r.succ) then 1 - (1 : ℝ) / (n : ℝ)
  else -((1 : ℝ) / (n : ℝ))

/-- Base quarterly reporting graph `E_0` (`deg(4) = 1`) for Theorem 7(2). -/
def baseQuarterlyGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl

/-- Weights on `baseQuarterlyGraph`: `500` on fine spans, `500,000` on `(0, 3)` and `(0, 4)`. -/
def baseQuarterlyEps (e : baseQuarterlyGraph.Edge) : ℝ :=
  if e.1 = (0, 3) ∨ e.1 = (0, 4) then 500000 else 500

/-- Quarterly reporting graph `E_0 ∪ {(2, 4)}` with fine semiannual relief edge `(2, 4)`. -/
def reliefQuarterlyGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (0, 4), (2, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl

/-- Weights on `reliefQuarterlyGraph`: `500` on fine spans (including `(2, 4)`), `500,000` on
`(0, 3)` and `(0, 4)`. -/
def reliefQuarterlyEps (e : reliefQuarterlyGraph.Edge) : ℝ :=
  if e.1 = (0, 3) ∨ e.1 = (0, 4) then 500000 else 500

/-- Prefix-plus-quarter span graph: every edge is either a prefix `(0, k)` or an atomic edge
`(k - 1, k)`. -/
def IsPrefixQuarterGraph {n : ℕ} (G : SpanGraph n) : Prop :=
  ∀ e ∈ G.edges, e.1 = 0 ∨ e.2.val = e.1.val + 1

/-- Total structural recursion computing greedy cumulative prefix coverage of periods `1..m`
(corresponding to `cum(m - 1)` in the specification, with `m = 0` returning `some []`). -/
def greedyCumAux {n : ℕ} (G : SpanGraph n) : (m : ℕ) → m ≤ n → Option (List G.Edge)
  | 0, _ => some []
  | k + 1, hk =>
    if hpref : ((0 : Fin (n + 1)), (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))) ∈ G.edges then
      some [⟨(0, ⟨k + 1, Nat.lt_succ_of_le hk⟩), hpref⟩]
    else if 0 < k then
      if hatom :
          ((⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)⟩ : Fin (n + 1)),
            (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))) ∈ G.edges then
        match greedyCumAux G k (Nat.le_of_succ_le hk) with
        | some prior =>
          some (prior ++ [⟨(⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)⟩,
            ⟨k + 1, Nat.lt_succ_of_le hk⟩), hatom⟩])
        | none => none
      else
        none
    else
      none

/-- Trailing atomic edges `(k, k + 1)` for `r < k ≤ l` if all lie in `G.edges`. -/
def greedyTrailingAtomic {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    (l : ℕ) → l < n → Option (List G.Edge)
  | 0, _ => some []
  | j + 1, hj =>
    if r.val < j + 1 then
      if hatom :
          ((⟨j + 1, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)),
            (⟨j + 2, Nat.succ_lt_succ hj⟩ : Fin (n + 1))) ∈ G.edges then
        match greedyTrailingAtomic G r j (Nat.lt_of_succ_lt hj) with
        | some rest =>
          some (rest ++ [⟨(⟨j + 1, Nat.lt_succ_of_lt hj⟩, ⟨j + 2, Nat.succ_lt_succ hj⟩), hatom⟩])
        | none => none
      else
        none
    else
      some []

/-- Scans `l = cur, ..., n - 1` upward for the first `l` such that `(0, l + 1)` and all trailing
atomic edges `(k, k + 1)` with `r < k ≤ l` lie in `G.edges`. Returns the list of `(0, l + 1)` and
these trailing edges, or `none` if no `l` succeeds. The initial call has `cur = r.val`. -/
def greedyFindPrefixFrom {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    (rem cur : ℕ) → cur + rem = n → Option (List G.Edge)
  | 0, _, _ => none
  | rem + 1, cur, hsum =>
    if hpref :
        ((0 : Fin (n + 1)),
          (⟨cur + 1, Nat.lt_succ_of_le
            (hsum ▸ Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) cur)⟩ :
              Fin (n + 1))) ∈ G.edges then
      match greedyTrailingAtomic G r cur (hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem)) with
      | some after =>
        some (⟨(0, ⟨cur + 1, Nat.lt_succ_of_le
          (hsum ▸ Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) cur)⟩), hpref⟩ :: after)
      | none =>
        greedyFindPrefixFrom G r rem (cur + 1)
          ((Nat.add_assoc cur 1 rem).trans ((congrArg (cur + ·) (Nat.add_comm 1 rem)).trans hsum))
    else
      greedyFindPrefixFrom G r rem (cur + 1)
        ((Nat.add_assoc cur 1 rem).trans ((congrArg (cur + ·) (Nat.add_comm 1 rem)).trans hsum))

/-- Edge list selected by the greedy cumulative-prefix disaggregation operator `G_pref(n, E, r)`. -/
def greedyPrefixEdges {n : ℕ} (G : SpanGraph n) (r : Fin n) : Option (List G.Edge) :=
  match greedyCumAux G r.val (Nat.le_of_lt r.isLt) with
  | none => none
  | some prior =>
    match greedyFindPrefixFrom G r (n - r.val) r.val (Nat.add_sub_of_le (Nat.le_of_lt r.isLt)) with
    | none => none
    | some suffix =>
      match suffix with
      | [] => none
      | pref :: after => some (pref :: (prior ++ after))

/-- Rounding error `∑_{e ∈ S_pref} ε_e` of `G_pref(n, E, r)` when it succeeds. -/
def greedyPrefixErr {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (r : Fin n) : Option ℝ :=
  (greedyPrefixEdges G r).map (fun L => (L.map ε).sum)

/-- Connected suffix-star spanning tree `{(k, n) : 0 ≤ k ≤ n - 1}` on `n + 1` vertices. -/
def suffixStarGraph (n : ℕ) (hn : 2 ≤ n) : SpanGraph n where
  edges := Finset.univ.image fun k : Fin n => (k.castSucc, Fin.last n)
  src_lt_dst := fun _ he =>
    let ⟨k, _, hk⟩ := Finset.mem_image.mp he
    hk ▸ Fin.castSucc_lt_last k
  mem_eFY :=
    Finset.mem_image.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _, rfl⟩

/-- Connected prefix-plus-quarter witness graph for Theorem 8(1) (`n ≥ 3`):
`{(0, j) : 1 ≤ j ≤ n - 3} ∪ {(0, n-2), (n-2, n-1), (0, n-1), (0, n)}`. -/
def prefixFinalWitnessGraph (n : ℕ) (hn : 3 ≤ n) : SpanGraph n where
  edges :=
    insert
      ((⟨n - 2, Nat.lt_succ_of_le (Nat.sub_le n 2)⟩ : Fin (n + 1)),
        (⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ : Fin (n + 1)))
      (Finset.univ.image fun k : Fin n => ((0 : Fin (n + 1)), k.succ))
  src_lt_dst := fun _ he =>
    (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hn)
          (Nat.lt_succ_self 1)))
      (fun h => let ⟨k, _, hk⟩ := Finset.mem_image.mp h; hk ▸ Fin.succ_pos k)
  mem_eFY :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Nat.zero_lt_one⟩,
        Finset.mem_univ _,
        Prod.ext rfl (Fin.ext (Nat.sub_add_cancel
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn)))⟩)

/-- Connected prefix-plus-quarter witness graph for Theorem 8(2) (`n ≥ 4`):
`{(0,1), (1,2), (0,2), (0,3), (0,4), (3,4)} ∪ {(0, j) : 5 ≤ j ≤ n}`. -/
def prefixMidWitnessGraph (n : ℕ) (hn : 4 ≤ n) : SpanGraph n where
  edges :=
    insert
      ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ : Fin (n + 1)),
        (⟨2, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hn))⟩ :
          Fin (n + 1)))
      (insert
        ((⟨3, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 3) hn)⟩ : Fin (n + 1)),
          (⟨4, Nat.lt_succ_of_le hn⟩ : Fin (n + 1)))
        (Finset.univ.image fun k : Fin n => ((0 : Fin (n + 1)), k.succ)))
  src_lt_dst := fun _ he =>
    (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_succ_self 1))
      (fun h1 => (Finset.mem_insert.mp h1).elim
        (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_succ_self 3))
        (fun h2 => let ⟨k, _, hk⟩ := Finset.mem_image.mp h2; hk ▸ Fin.succ_pos k))
  mem_eFY :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) Nat.zero_lt_one⟩,
        Finset.mem_univ _,
        Prod.ext rfl (Fin.ext (Nat.sub_add_cancel
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)))⟩))

/-- Connected simple span graph witness for Theorem 8(3) (`n ≥ 4`):
`{(0, n), (0, 1), ..., (n-2, n-1), (1, n-1), (1, n)}`. -/
def generalPrefixWitnessGraph (n : ℕ) (hn : 4 ≤ n) : SpanGraph n where
  edges :=
    insert ((0 : Fin (n + 1)), Fin.last n)
      (insert
        ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ :
            Fin (n + 1)),
          (⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ : Fin (n + 1)))
        (insert
          ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ :
              Fin (n + 1)),
            Fin.last n)
          ((Finset.univ.filter fun r : Fin n => r.val + 1 < n).image
            fun r : Fin n => (r.castSucc, r.succ))))
  src_lt_dst := fun _ he =>
    (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn))
      (fun h1 => (Finset.mem_insert.mp h1).elim
        (fun h => h ▸ Fin.mk_lt_mk.mpr
          (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hn)))
        (fun h2 => (Finset.mem_insert.mp h2).elim
          (fun h => h ▸ Fin.mk_lt_mk.mpr
            (Nat.lt_of_lt_of_le
              (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) hn))
          (fun h3 => let ⟨_, _, hr⟩ := Finset.mem_image.mp h3; hr ▸ Fin.castSucc_lt_succ)))
  mem_eFY := Finset.mem_insert_self _ _

/-- Witness edge weights for Theorem 8(1) (`R ≥ 2`): coarse `εMax` on `(0, n - 1)` and fine `εMin`
on every other edge of `prefixFinalWitnessGraph n hn`. -/
def prefixFinalWitnessEps (n : ℕ) (hn : 3 ≤ n) (εMin εMax : ℝ)
    (e : (prefixFinalWitnessGraph n hn).Edge) : ℝ :=
  if e.1.1.val = 0 ∧ e.1.2.val = n - 1 then εMax else εMin

/-- Witness edge weights for Theorem 8(2) (`R ≥ 2`): coarse `εMax` on `(0, 2)` and `(0, 3)` and
fine `εMin` on every other edge of `prefixMidWitnessGraph n hn`. -/
def prefixMidWitnessEps (n : ℕ) (hn : 4 ≤ n) (εMin εMax : ℝ)
    (e : (prefixMidWitnessGraph n hn).Edge) : ℝ :=
  if e.1.1.val = 0 ∧ (e.1.2.val = 2 ∨ e.1.2.val = 3) then εMax else εMin

/-- Witness edge weights for Theorem 8(3b): fine `εMin` on the two shortcut edges `(1, n - 1)`
and `(1, n)`, and coarse `εMax` on every other edge of `generalPrefixWitnessGraph n hn`. -/
def generalPrefixWitnessEps (n : ℕ) (hn : 4 ≤ n) (εMin εMax : ℝ)
    (e : (generalPrefixWitnessGraph n hn).Edge) : ℝ :=
  if e.1.1.val = 1 ∧ (e.1.2.val = n - 1 ∨ e.1.2.val = n) then εMin else εMax

/-! ### 5. Integer Round-Half-Up Consistency and Total Unimodularity (Theorems 9–10) -/

/-- Exact integer round-half-up (half toward `+∞`) quantization with unit `u ≥ 1`, using
Euclidean division `Int.ediv` (equal to floor division for `u > 0`). -/
def roundHalfUp (u : ℕ) (x : ℤ) : ℤ :=
  (u : ℤ) * Int.ediv (x + ((u / 2 : ℕ) : ℤ)) (u : ℤ)

/-- Integer arc weights of the round-half-up difference digraph on `G^↔`:
forward `(i → j)` has weight `y_e + ⌊(u_e - 1) / 2⌋`, backward `(j → i)` has weight
`-y_e + ⌊u_e / 2⌋`. -/
def rhuArcWeight {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (y : G.Edge → ℤ) :
    G.Edge ⊕ G.Edge → ℤ
  | Sum.inl e => y e + (((u e - 1) / 2 : ℕ) : ℤ)
  | Sum.inr e => -y e + ((u e / 2 : ℕ) : ℤ)

/-- Forward-arc sum of `y` along a list of directed arcs in `G^↔` (counted with multiplicity). -/
def fwdYSum {n : ℕ} {G : SpanGraph n} (y : G.Edge → ℤ) (L : List (G.Edge ⊕ G.Edge)) : ℤ :=
  (L.map fun a => match a with | Sum.inl e => y e | Sum.inr _ => 0).sum

/-- Backward-arc sum of `y` along a list of directed arcs in `G^↔` (counted with multiplicity). -/
def bwdYSum {n : ℕ} {G : SpanGraph n} (y : G.Edge → ℤ) (L : List (G.Edge ⊕ G.Edge)) : ℤ :=
  (L.map fun a => match a with | Sum.inl _ => 0 | Sum.inr e => y e).sum

/-- Forward-arc sum of upper half-widths `b_e = ⌊(u_e - 1) / 2⌋` along `L`. -/
def fwdBSum {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (L : List (G.Edge ⊕ G.Edge)) : ℤ :=
  (L.map fun a => match a with | Sum.inl e => (((u e - 1) / 2 : ℕ) : ℤ) | Sum.inr _ => 0).sum

/-- Backward-arc sum of lower half-widths `a_e = ⌊u_e / 2⌋` along `L`. -/
def bwdASum {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (L : List (G.Edge ⊕ G.Edge)) : ℤ :=
  (L.map fun a => match a with | Sum.inl _ => 0 | Sum.inr e => ((u e / 2 : ℕ) : ℤ)).sum

/-- Quarterly mixed-scale quantization units on `C_5`: `u_1 = u_2 = 1000`, `u_3 = u_4 = u_FY = 1`. -/
def quarterlyMixedUnits (e : (cycleSpanGraph 4 (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))).Edge) : ℕ :=
  if e.1 = (0, 1) ∨ e.1 = (1, 2) then 1000 else 1

/-- Source endpoint in the non-negative augmented digraph `D_{≥0}(y, u)`, adjoining zero-weight
monotonicity arcs `r.succ → r.castSucc` for each `r : Fin n`. -/
def nonnegRHUSrc {n : ℕ} (G : SpanGraph n) : (G.Edge ⊕ G.Edge) ⊕ Fin n → Fin (n + 1)
  | Sum.inl a => bidirSrc G a
  | Sum.inr r => r.succ

/-- Destination endpoint in `D_{≥0}(y, u)`. -/
def nonnegRHUDst {n : ℕ} (G : SpanGraph n) : (G.Edge ⊕ G.Edge) ⊕ Fin n → Fin (n + 1)
  | Sum.inl a => bidirDst G a
  | Sum.inr r => r.castSucc

/-- Integer arc weights of `D_{≥0}(y, u)`. -/
def nonnegRHUWeight {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (y : G.Edge → ℤ) :
    (G.Edge ⊕ G.Edge) ⊕ Fin n → ℤ
  | Sum.inl a => rhuArcWeight u y a
  | Sum.inr _ => 0

/-- Full transpose of the directed node-arc incidence matrix of `D_{≥0}(y, u)` on all `n + 1`
vertices `Fin (n + 1)` (before deleting the `P_0 = 0` column). -/
def nonnegFullConstraintMatrix {n : ℕ} (G : SpanGraph n) :
    Matrix ((G.Edge ⊕ G.Edge) ⊕ Fin n) (Fin (n + 1)) ℤ :=
  fun a v =>
    (if nonnegRHUDst G a = v then (1 : ℤ) else 0) -
    (if nonnegRHUSrc G a = v then 1 else 0)

/-- Transpose of the directed node-arc incidence matrix of `D_{≥0}(y, u)` with the `P_0 = 0`
column deleted (rows indexed by arcs, columns indexed by non-root vertices `Fin n`, mapping
column `k` to vertex `k.succ`). -/
def nonnegConstraintMatrix {n : ℕ} (G : SpanGraph n) :
    Matrix ((G.Edge ⊕ G.Edge) ⊕ Fin n) (Fin n) ℤ :=
  fun a k =>
    (if nonnegRHUDst G a = k.succ then (1 : ℤ) else 0) -
    (if nonnegRHUSrc G a = k.succ then 1 else 0)

/-- Total unimodularity of an integer matrix: every square submatrix has determinant in
`{-1, 0, 1}`. -/
def IsTotallyUnimodular {R C : Type} (M : Matrix R C ℤ) : Prop :=
  ∀ (k : ℕ) (rows : Fin k → R) (cols : Fin k → C),
    (Matrix.submatrix M rows cols).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Connected quarterly witness graph for Theorem 10(2) and 10(3a):
`E = {(0,1), (1,2), (2,3), (0,3), (0,4)}`. -/
def signGateFiveEdgeGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl

/-- Quantization units for the false-refusal witness (Theorem 10(2)). -/
def signGateFalseRefusalUnits (e : signGateFiveEdgeGraph.Edge) : ℕ :=
  if e.1 = (0, 4) then 1000000 else if e.1 = (0, 3) then 1000 else 1

/-- Reported values for the false-refusal witness (Theorem 10(2)). -/
def signGateFalseRefusalObs (e : signGateFiveEdgeGraph.Edge) : ℤ :=
  if e.1 = (0, 4) then 10000000
  else if e.1 = (0, 3) then 10200000
  else 3400000

/-- Reported values for the cycle-inconsistency false-acceptance witness (Theorem 10(3a)). -/
def signGateCycleInconsistentObs (e : signGateFiveEdgeGraph.Edge) : ℤ :=
  if e.1 = (0, 4) then 15000
  else if e.1 = (0, 3) then 10000
  else 1000

/-- Connected prefix-star witness graph `E = {(0,1), (0,2), (0,3), (0,4)}` for Theorem 10(3b). -/
def signGateMonoGraph : SpanGraph 4 where
  edges := {(0, 1), (0, 2), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl

/-- Reported values for the monotonicity-inconsistency witness (Theorem 10(3b)). -/
def signGateMonoObs (e : signGateMonoGraph.Edge) : ℤ :=
  if e.1 = (0, 1) then 0
  else if e.1 = (0, 2) then 1500000
  else if e.1 = (0, 3) then 1000000
  else 2000000

/-! ### 6. Multi-Scale Tolerance Graph and Greedy Clique Partitioning (Theorems 11–12) -/

/-- Inferred trailing-divisibility scale `s_{B,K}(v) = max {B^k : 0 ≤ k ≤ K, B^k ∣ v}`. -/
def inferredScale (B K : ℕ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun k : Fin (K + 1) => ((B ^ k.val : ℕ) : ℤ) ∣ v).sup'
    ⟨⟨0, Nat.succ_pos K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pow_zero B).symm ▸ one_dvd v⟩⟩
    (fun k => B ^ k.val)

/-- Coarser-scale round-half-up tolerance relation `a ∼_{B,K} b` in exact integer arithmetic
(`⌊(2a + u) / (2u)⌋ = ⌊(2b + u) / (2u)⌋` with the coarser inferred scale `u = max(s(a), s(b))`).
For even `B ≥ 2` and `K ≥ 1` it is transitive iff `(B, K) = (2, 1)`. -/
def simBK (B K : ℕ) (a b : ℤ) : Prop :=
  let u : ℤ := (max (inferredScale B K a) (inferredScale B K b) : ℕ)
  Int.ediv (2 * a + u) (2 * u) = Int.ediv (2 * b + u) (2 * u)

/-- Closed form that, for even `B ≥ 2` and `K ≥ 1`, is the exact maximum 2-step multiplicative
drift on strictly positive integers under `∼_{B,K}`. -/
noncomputable def maxPosDrift (B K : ℕ) : ℝ :=
  if 4 ≤ B then 3 - 2 / ((B ^ K : ℕ) : ℝ)
  else if 2 ≤ K then 4
  else 2

/-- Sequential greedy clique insertion: place `t` into the first existing block where it is
adjacent to every member, or append a new singleton block `{t}`. -/
def greedyInsert {L : Type} [DecidableEq L] (adj : L → L → Prop) [DecidableRel adj] :
    List (Finset L) → L → List (Finset L)
  | [], t => [{t}]
  | C :: rest, t =>
    if ∀ v ∈ C, adj t v then insert t C :: rest
    else C :: greedyInsert adj rest t

/-- Unordered family of blocks produced by greedy clique partitioning along the priority list `σ`.
It is a set partition of `L` when `σ` lists every element of `L` exactly once. -/
def greedyCliquePartition {L : Type} [DecidableEq L] (adj : L → L → Prop) [DecidableRel adj]
    (σ : List L) : Finset (Finset L) :=
  (σ.foldl (greedyInsert adj) []).toFinset

/-- A simple undirected graph `(L, adj)` is a cluster graph (disjoint union of cliques) iff it
contains no induced 3-vertex path `P_3`. -/
def IsClusterGraph {L : Type} (adj : L → L → Prop) : Prop :=
  ∀ a b c : L, adj a b → adj b c → a ≠ c → adj a c

/-- Tag compatibility graph adjacency: distinct tags sharing at least `s` spans and agreeing
under `∼_{B,K}` on every shared span. -/
def tagCompatAdj {L S : Type} [DecidableEq S] (B K s : ℕ)
    (spans : L → Finset S) (val : L → S → ℤ) (t₁ t₂ : L) : Prop :=
  t₁ ≠ t₂ ∧
    s ≤ (spans t₁ ∩ spans t₂).card ∧
    ∀ sp ∈ spans t₁ ∩ spans t₂, simBK B K (val t₁ sp) (val t₂ sp)

end IntervalFlowRoundingGap
