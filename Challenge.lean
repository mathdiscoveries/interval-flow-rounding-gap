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
@[expose] public section
namespace IntervalFlowRoundingGap
open Filter Topology
open scoped ENNReal
structure SpanGraph (n : ℕ) where
  edges : Finset (Fin (n + 1) × Fin (n + 1))
  src_lt_dst : ∀ e ∈ edges, e.1 < e.2
  mem_eFY : (0, Fin.last n) ∈ edges
abbrev SpanGraph.Edge {n : ℕ} (G : SpanGraph n) : Type := {e : Fin (n + 1) × Fin (n + 1) // e ∈ G.edges}
def SpanGraph.eFY {n : ℕ} (G : SpanGraph n) : G.Edge := ⟨(0, Fin.last n), G.mem_eFY⟩
abbrev SpanGraph.NonFYEdge {n : ℕ} (G : SpanGraph n) : Type := {e : G.Edge // e ≠ G.eFY}
inductive DirWalk {V A : Type} (src dst : A → V) : V → V → Type where
  | nil (u : V) : DirWalk src dst u u
  | cons {u v w : V} (a : A) (hsrc : src a = u) (hdst : dst a = v)
      (rest : DirWalk src dst v w) : DirWalk src dst u w
def DirWalk.arcs {V A : Type} {src dst : A → V} {u v : V} :
    DirWalk src dst u v → List A
  | .nil _ => []
  | .cons a _ _ rest => a :: rest.arcs
def DirWalk.weight {V A : Type} {src dst : A → V} (w : A → ℝ) {u v : V} :
    DirWalk src dst u v → ℝ
  | .nil _ => 0
  | .cons a _ _ rest => w a + rest.weight w
def DirWalk.intWeight {V A : Type} {src dst : A → V} (w : A → ℤ) {u v : V} :
    DirWalk src dst u v → ℤ
  | .nil _ => 0
  | .cons a _ _ rest => w a + rest.intWeight w
def HasNegDirCycle {V A : Type} (src dst : A → V) (w : A → ℝ) : Prop := ∃ (u : V) (c : DirWalk src dst u u), c.weight w < 0
def HasNegIntDirCycle {V A : Type} (src dst : A → V) (w : A → ℤ) : Prop := ∃ (u : V) (c : DirWalk src dst u u), c.intWeight w < 0
noncomputable def dirDist {V A : Type} (src dst : A → V) (w : A → ℝ) (u v : V) : ℝ := sInf {d : ℝ | ∃ p : DirWalk src dst u v, p.weight w = d}
def undirArcSrc {V E : Type} (src dst : E → V) : E × Bool → V
  | (e, true) => src e
  | (e, false) => dst e
def undirArcDst {V E : Type} (src dst : E → V) : E × Bool → V
  | (e, true) => dst e
  | (e, false) => src e
def undirWalkFlow {V E : Type} [DecidableEq E] {src dst : E → V} {u v : V} :
    DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v → E → ℝ
  | .nil _ => fun _ => 0
  | .cons (e, true) _ _ rest => fun x => (if x = e then 1 else 0) + undirWalkFlow rest x
  | .cons (e, false) _ _ rest => fun x => (if x = e then -1 else 0) + undirWalkFlow rest x
def UndirReachable {V E : Type} (src dst : E → V) (S : Finset E) (u v : V) : Prop := Nonempty (DirWalk
    (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
    (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1)) u v)
def UndirConnected {V E : Type} (src dst : E → V) (S : Finset E) : Prop := ∀ u v : V, UndirReachable src dst S u v
noncomputable def undirDistOn {V E : Type} (src dst : E → V) (w : E → ℝ) (S : Finset E)
    (u v : V) : ℝ := dirDist
    (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
    (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1))
    (fun a => w a.1.1) u v
def SpanGraph.IsConnected {n : ℕ} (G : SpanGraph n) : Prop := UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) Finset.univ
def SpanGraph.ReachableWithoutFY {n : ℕ} (G : SpanGraph n) (u v : Fin (n + 1)) : Prop := UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    (Finset.univ.erase G.eFY) u v
def SpanGraph.IsConnectedWithoutFY {n : ℕ} (G : SpanGraph n) : Prop := UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    (Finset.univ.erase G.eFY)
noncomputable def undirDist {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ)
    (u v : Fin (n + 1)) : ℝ := undirDistOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε Finset.univ u v
noncomputable def undirDistWithoutFY {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ)
    (u v : Fin (n + 1)) : ℝ := undirDistOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε
    (Finset.univ.erase G.eFY) u v
def contractMap {n : ℕ} (hn : 0 < n) (v : Fin (n + 1)) : Fin n := if h : v.val < n then ⟨v.val, h⟩ else ⟨0, hn⟩
def contractedSrc {n : ℕ} (G : SpanGraph n) (hn : 0 < n) (e : G.NonFYEdge) : Fin n := contractMap hn e.1.1.1
def contractedDst {n : ℕ} (G : SpanGraph n) (hn : 0 < n) (e : G.NonFYEdge) : Fin n := contractMap hn e.1.1.2
noncomputable def contractedDist {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (u v : Fin n) : ℝ := undirDistOn (contractedSrc G hn) (contractedDst G hn) (fun e => ε e.1) Finset.univ u v
def IsContractedSpanningTree {n : ℕ} (G : SpanGraph n) (hn : 0 < n)
    (T' : Finset G.NonFYEdge) : Prop := UndirConnected (contractedSrc G hn) (contractedDst G hn) T' ∧ T'.card + 1 = n
def IsContractedMST {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (T' : Finset G.NonFYEdge) : Prop := IsContractedSpanningTree G hn T' ∧ ∀ S' : Finset G.NonFYEdge, IsContractedSpanningTree G hn S' → (∑ e ∈ T', ε e.1) ≤ ∑ e ∈ S', ε e.1
def liftContractedTree {n : ℕ} (G : SpanGraph n) (T' : Finset G.NonFYEdge) : Finset G.Edge := insert G.eFY (T'.map ⟨Subtype.val, Subtype.val_injective⟩)
noncomputable def deltaMax {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => contractedDist G ε hn (contractMap hn r.castSucc) (contractMap hn r.succ))
noncomputable def deltaAvg {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := (∑ r : Fin n, contractedDist G ε hn (contractMap hn r.castSucc) (contractMap hn r.succ)) /
    (n : ℝ)
def IsFYSpanningTree {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge) : Prop := G.eFY ∈ T ∧ UndirConnected (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T ∧ T.card = n
noncomputable def treePathEdges {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge)
    (u v : Fin (n + 1)) : Finset G.Edge := open Classical in
  T.filter fun e => ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u v
noncomputable def treeFlow {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge)
    (u v : Fin (n + 1)) (e : G.Edge) : ℤ := open Classical in
  if e ∈ T ∧ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u e.1.1 ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) v e.1.2 then 1
  else if e ∈ T ∧ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) u e.1.2 ∧
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) v e.1.1 then -1
  else 0
noncomputable def treeFlowEst {n : ℕ} (G : SpanGraph n) (T : Finset G.Edge) (r : Fin n) :
    G.Edge → ℤ := treeFlow G T r.castSucc r.succ
noncomputable def treeCost {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n)
    (T : Finset G.Edge) : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => ∑ e ∈ treePathEdges G T r.castSucc r.succ, ε e)
def cumPotential {n : ℕ} (q : Fin n → ℝ) (v : Fin (n + 1)) : ℝ := ∑ k : Fin n, if k.val < v.val then q k else 0
def spanVal {n : ℕ} (q : Fin n → ℝ) (e : Fin (n + 1) × Fin (n + 1)) : ℝ := cumPotential q e.2 - cumPotential q e.1
def intCumPotential {n : ℕ} (q : Fin n → ℤ) (v : Fin (n + 1)) : ℤ := ∑ k : Fin n, if k.val < v.val then q k else 0
def intSpanVal {n : ℕ} (q : Fin n → ℤ) (e : Fin (n + 1) × Fin (n + 1)) : ℤ := intCumPotential q e.2 - intCumPotential q e.1
def FeasibleFlowPolytope {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (y : G.Edge → ℝ) :
    Set (Fin n → ℝ) := {q | ∀ e : G.Edge, |spanVal q e.1 - y e| ≤ ε e}
def ConsistentObs {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) : Set (G.Edge → ℝ) := {y | (FeasibleFlowPolytope G ε y).Nonempty}
def linEst {n : ℕ} {G : SpanGraph n} (α : G.Edge → ℝ) (y : G.Edge → ℝ) : ℝ := ∑ e : G.Edge, α e * y e
def IsUnbiased {n : ℕ} (G : SpanGraph n) (r : Fin n) (α : G.Edge → ℝ) : Prop := ∀ q : Fin n → ℝ, linEst α (fun e => spanVal q e.1) = q r
def IsUnitFlowOn {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (u v : V) (α : E → ℝ) : Prop := ∀ w : V, (∑ e : E, if src e = w then α e else 0) - (∑ e : E, if dst e = w then α e else 0) =
    (if w = u then (1 : ℝ) else 0) - (if w = v then 1 else 0)
def IsUnitFlow {n : ℕ} (G : SpanGraph n) (u v : Fin (n + 1)) (α : G.Edge → ℝ) : Prop := IsUnitFlowOn (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) u v α
def weightedL1 {n : ℕ} {G : SpanGraph n} (ε : G.Edge → ℝ) (α : G.Edge → ℝ) : ℝ := ∑ e : G.Edge, ε e * |α e|
noncomputable def worstCaseErr {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (r : Fin n)
    (qHat : (G.Edge → ℝ) → ℝ) : ℝ≥0∞ := ⨆ (y : G.Edge → ℝ) (_ : y ∈ ConsistentObs G ε)
    (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y), ENNReal.ofReal |qHat y - q r|
def IsConservedLin {n : ℕ} (G : SpanGraph n) (α : Fin n → G.Edge → ℝ) : Prop := ∀ y : G.Edge → ℝ, (∑ r : Fin n, linEst (α r) y) = y G.eFY
def IsFeasibleFrac {n : ℕ} (G : SpanGraph n) (α : Fin n → G.Edge → ℝ) : Prop := (∀ r : Fin n, IsUnbiased G r (α r)) ∧ IsConservedLin G α
def IsFeasibleInt {n : ℕ} (G : SpanGraph n) (β : Fin n → G.Edge → ℤ) : Prop := IsFeasibleFrac G (fun r e => (β r e : ℝ))
def maxRowErr {n : ℕ} {G : SpanGraph n} (hn : 0 < n) (ε : G.Edge → ℝ)
    (α : Fin n → G.Edge → ℝ) : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun r : Fin n => weightedL1 ε (α r))
noncomputable def optFree {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun r : Fin n => sInf {c : ℝ | ∃ α : G.Edge → ℝ, IsUnbiased G r α ∧ weightedL1 ε α = c})
noncomputable def optFrac {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := sInf {c : ℝ | ∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧ maxRowErr hn ε α = c}
noncomputable def optInt {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := sInf {c : ℝ | ∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
    maxRowErr hn ε (fun r e => (β r e : ℝ)) = c}
noncomputable def optTree {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hn : 0 < n) : ℝ := sInf {c : ℝ | ∃ T : Finset G.Edge, IsFYSpanningTree G T ∧ treeCost G ε hn T = c}
def bidirSrc {n : ℕ} (G : SpanGraph n) : G.Edge ⊕ G.Edge → Fin (n + 1)
  | Sum.inl e => e.1.1
  | Sum.inr e => e.1.2
def bidirDst {n : ℕ} (G : SpanGraph n) : G.Edge ⊕ G.Edge → Fin (n + 1)
  | Sum.inl e => e.1.2
  | Sum.inr e => e.1.1
def bidirWeight {n : ℕ} {G : SpanGraph n} (ε y : G.Edge → ℝ) : G.Edge ⊕ G.Edge → ℝ
  | Sum.inl e => ε e + y e
  | Sum.inr e => ε e - y e
noncomputable def chebEst {n : ℕ} (G : SpanGraph n) (ε y : G.Edge → ℝ) (r : Fin n) : ℝ := (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ -
    dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc) / 2
noncomputable def chebRadius {n : ℕ} (G : SpanGraph n) (ε y : G.Edge → ℝ) (r : Fin n) : ℝ := (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ +
    dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc) / 2
def withFYWeight {n : ℕ} (G : SpanGraph n) (ε₀ : G.NonFYEdge → ℝ) (M : ℝ) : G.Edge → ℝ := fun e => if h : e = G.eFY then M else ε₀ ⟨e, h⟩
def unicyclicFiveEdgeGraph : SpanGraph 4 where
  edges := {(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl
def unicyclicFiveEdgeEps (e : unicyclicFiveEdgeGraph.Edge) : ℝ := if e.1 = (0, 2) then 1
  else if e.1 = (0, 3) then 2
  else if e.1 = (0, 4) then 5
  else 1
def cycleSpanGraph (n : ℕ) (hn : 2 ≤ n) : SpanGraph n where
  edges := insert (0, Fin.last n) (Finset.univ.image fun r : Fin n => (r.castSucc, r.succ))
  src_lt_dst := fun _ he => (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
      (fun h => let ⟨_, _, hr⟩ := Finset.mem_image.mp h; hr ▸ Fin.castSucc_lt_succ)
  mem_eFY := Finset.mem_insert_self _ _
def cycleAtomicEdge (n : ℕ) (hn : 2 ≤ n) (r : Fin n) : (cycleSpanGraph n hn).Edge := ⟨(r.castSucc, r.succ),
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
def cycleWeights (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (e : (cycleSpanGraph n hn).Edge) : ℝ := if e = (cycleSpanGraph n hn).eFY then M else 1
def cycleZeroAtomicWeights (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (e : (cycleSpanGraph n hn).Edge) : ℝ := if e = (cycleSpanGraph n hn).eFY then M else 0
noncomputable def cycleEqualSplit (n : ℕ) (hn : 2 ≤ n) (r : Fin n)
    (e : (cycleSpanGraph n hn).Edge) : ℝ := if e = (cycleSpanGraph n hn).eFY then (1 : ℝ) / (n : ℝ)
  else if e.1 = (r.castSucc, r.succ) then 1 - (1 : ℝ) / (n : ℝ)
  else -((1 : ℝ) / (n : ℝ))
def baseQuarterlyGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl
def baseQuarterlyEps (e : baseQuarterlyGraph.Edge) : ℝ := if e.1 = (0, 3) ∨ e.1 = (0, 4) then 500000 else 500
def reliefQuarterlyGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (0, 4), (2, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl
def reliefQuarterlyEps (e : reliefQuarterlyGraph.Edge) : ℝ := if e.1 = (0, 3) ∨ e.1 = (0, 4) then 500000 else 500
def IsPrefixQuarterGraph {n : ℕ} (G : SpanGraph n) : Prop := ∀ e ∈ G.edges, e.1 = 0 ∨ e.2.val = e.1.val + 1
def greedyCumAux {n : ℕ} (G : SpanGraph n) : (m : ℕ) → m ≤ n → Option (List G.Edge)
  | 0, _ => some []
  | k + 1, hk => if hpref : ((0 : Fin (n + 1)), (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))) ∈ G.edges then some [⟨(0, ⟨k + 1, Nat.lt_succ_of_le hk⟩), hpref⟩]
    else if 0 < k then if hatom :
          ((⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)⟩ : Fin (n + 1)), (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))) ∈ G.edges then
        match greedyCumAux G k (Nat.le_of_succ_le hk) with
        | some prior => some (prior ++ [⟨(⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)⟩, ⟨k + 1, Nat.lt_succ_of_le hk⟩), hatom⟩])
        | none => none
      else none
    else none
def greedyTrailingAtomic {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    (l : ℕ) → l < n → Option (List G.Edge)
  | 0, _ => some []
  | j + 1, hj => if r.val < j + 1 then if hatom :
          ((⟨j + 1, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)), (⟨j + 2, Nat.succ_lt_succ hj⟩ : Fin (n + 1))) ∈ G.edges then match greedyTrailingAtomic G r j (Nat.lt_of_succ_lt hj) with
        | some rest => some (rest ++ [⟨(⟨j + 1, Nat.lt_succ_of_lt hj⟩, ⟨j + 2, Nat.succ_lt_succ hj⟩), hatom⟩])
        | none => none
      else none
    else some []
def greedyFindPrefixFrom {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    (rem cur : ℕ) → cur + rem = n → Option (List G.Edge)
  | 0, _, _ => none
  | rem + 1, cur, hsum => if hpref :
        ((0 : Fin (n + 1)), (⟨cur + 1, Nat.lt_succ_of_le
            (hsum ▸ Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) cur)⟩ :
              Fin (n + 1))) ∈ G.edges then match greedyTrailingAtomic G r cur (hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem)) with
      | some after => some (⟨(0, ⟨cur + 1, Nat.lt_succ_of_le
          (hsum ▸ Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) cur)⟩), hpref⟩ :: after)
      | none => greedyFindPrefixFrom G r rem (cur + 1)
          ((Nat.add_assoc cur 1 rem).trans ((congrArg (cur + ·) (Nat.add_comm 1 rem)).trans hsum))
    else greedyFindPrefixFrom G r rem (cur + 1)
        ((Nat.add_assoc cur 1 rem).trans ((congrArg (cur + ·) (Nat.add_comm 1 rem)).trans hsum))
def greedyPrefixEdges {n : ℕ} (G : SpanGraph n) (r : Fin n) : Option (List G.Edge) := match greedyCumAux G r.val (Nat.le_of_lt r.isLt) with
  | none => none
  | some prior => match greedyFindPrefixFrom G r (n - r.val) r.val (Nat.add_sub_of_le (Nat.le_of_lt r.isLt)) with
    | none => none
    | some suffix => match suffix with
      | [] => none
      | pref :: after => some (pref :: (prior ++ after))
def greedyPrefixErr {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (r : Fin n) : Option ℝ := (greedyPrefixEdges G r).map (fun L => (L.map ε).sum)
def suffixStarGraph (n : ℕ) (hn : 2 ≤ n) : SpanGraph n where
  edges := Finset.univ.image fun k : Fin n => (k.castSucc, Fin.last n)
  src_lt_dst := fun _ he =>
    let ⟨k, _, hk⟩ := Finset.mem_image.mp he
    hk ▸ Fin.castSucc_lt_last k
  mem_eFY := Finset.mem_image.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _, rfl⟩
def prefixFinalWitnessGraph (n : ℕ) (hn : 3 ≤ n) : SpanGraph n where
  edges := insert
      ((⟨n - 2, Nat.lt_succ_of_le (Nat.sub_le n 2)⟩ : Fin (n + 1)), (⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ : Fin (n + 1)))
      (Finset.univ.image fun k : Fin n => ((0 : Fin (n + 1)), k.succ))
  src_lt_dst := fun _ he => (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hn)
          (Nat.lt_succ_self 1)))
      (fun h => let ⟨k, _, hk⟩ := Finset.mem_image.mp h; hk ▸ Fin.succ_pos k)
  mem_eFY := Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Nat.zero_lt_one⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext (Nat.sub_add_cancel
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn)))⟩)
def prefixMidWitnessGraph (n : ℕ) (hn : 4 ≤ n) : SpanGraph n where
  edges := insert
      ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ : Fin (n + 1)),
        (⟨2, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hn))⟩ :
          Fin (n + 1)))
      (insert
        ((⟨3, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 3) hn)⟩ : Fin (n + 1)), (⟨4, Nat.lt_succ_of_le hn⟩ : Fin (n + 1)))
        (Finset.univ.image fun k : Fin n => ((0 : Fin (n + 1)), k.succ)))
  src_lt_dst := fun _ he => (Finset.mem_insert.mp he).elim
      (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_succ_self 1))
      (fun h1 => (Finset.mem_insert.mp h1).elim
        (fun h => h ▸ Fin.mk_lt_mk.mpr (Nat.lt_succ_self 3))
        (fun h2 => let ⟨k, _, hk⟩ := Finset.mem_image.mp h2; hk ▸ Fin.succ_pos k))
  mem_eFY := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) Nat.zero_lt_one⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext (Nat.sub_add_cancel
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)))⟩))
def generalPrefixWitnessGraph (n : ℕ) (hn : 4 ≤ n) : SpanGraph n where
  edges := insert ((0 : Fin (n + 1)), Fin.last n)
      (insert
        ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ :
            Fin (n + 1)), (⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩ : Fin (n + 1)))
        (insert
          ((⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) hn)⟩ :
              Fin (n + 1)), Fin.last n)
          ((Finset.univ.filter fun r : Fin n => r.val + 1 < n).image
            fun r : Fin n => (r.castSucc, r.succ))))
  src_lt_dst := fun _ he => (Finset.mem_insert.mp he).elim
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
def prefixFinalWitnessEps (n : ℕ) (hn : 3 ≤ n) (εMin εMax : ℝ)
    (e : (prefixFinalWitnessGraph n hn).Edge) : ℝ := if e.1.1.val = 0 ∧ e.1.2.val = n - 1 then εMax else εMin
def prefixMidWitnessEps (n : ℕ) (hn : 4 ≤ n) (εMin εMax : ℝ)
    (e : (prefixMidWitnessGraph n hn).Edge) : ℝ := if e.1.1.val = 0 ∧ (e.1.2.val = 2 ∨ e.1.2.val = 3) then εMax else εMin
def generalPrefixWitnessEps (n : ℕ) (hn : 4 ≤ n) (εMin εMax : ℝ)
    (e : (generalPrefixWitnessGraph n hn).Edge) : ℝ := if e.1.1.val = 1 ∧ (e.1.2.val = n - 1 ∨ e.1.2.val = n) then εMin else εMax
def roundHalfUp (u : ℕ) (x : ℤ) : ℤ := (u : ℤ) * Int.ediv (x + ((u / 2 : ℕ) : ℤ)) (u : ℤ)
def rhuArcWeight {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (y : G.Edge → ℤ) :
    G.Edge ⊕ G.Edge → ℤ
  | Sum.inl e => y e + (((u e - 1) / 2 : ℕ) : ℤ)
  | Sum.inr e => -y e + ((u e / 2 : ℕ) : ℤ)
def fwdYSum {n : ℕ} {G : SpanGraph n} (y : G.Edge → ℤ) (L : List (G.Edge ⊕ G.Edge)) : ℤ := (L.map fun a => match a with | Sum.inl e => y e | Sum.inr _ => 0).sum
def bwdYSum {n : ℕ} {G : SpanGraph n} (y : G.Edge → ℤ) (L : List (G.Edge ⊕ G.Edge)) : ℤ := (L.map fun a => match a with | Sum.inl _ => 0 | Sum.inr e => y e).sum
def fwdBSum {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (L : List (G.Edge ⊕ G.Edge)) : ℤ :=
  (L.map fun a => match a with | Sum.inl e => (((u e - 1) / 2 : ℕ) : ℤ) | Sum.inr _ => 0).sum
def bwdASum {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (L : List (G.Edge ⊕ G.Edge)) : ℤ := (L.map fun a => match a with | Sum.inl _ => 0 | Sum.inr e => ((u e / 2 : ℕ) : ℤ)).sum
def quarterlyMixedUnits (e : (cycleSpanGraph 4 (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))).Edge) : ℕ := if e.1 = (0, 1) ∨ e.1 = (1, 2) then 1000 else 1
def nonnegRHUSrc {n : ℕ} (G : SpanGraph n) : (G.Edge ⊕ G.Edge) ⊕ Fin n → Fin (n + 1)
  | Sum.inl a => bidirSrc G a
  | Sum.inr r => r.succ
def nonnegRHUDst {n : ℕ} (G : SpanGraph n) : (G.Edge ⊕ G.Edge) ⊕ Fin n → Fin (n + 1)
  | Sum.inl a => bidirDst G a
  | Sum.inr r => r.castSucc
def nonnegRHUWeight {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (y : G.Edge → ℤ) :
    (G.Edge ⊕ G.Edge) ⊕ Fin n → ℤ
  | Sum.inl a => rhuArcWeight u y a
  | Sum.inr _ => 0
def nonnegFullConstraintMatrix {n : ℕ} (G : SpanGraph n) :
    Matrix ((G.Edge ⊕ G.Edge) ⊕ Fin n) (Fin (n + 1)) ℤ := fun a v => (if nonnegRHUDst G a = v then (1 : ℤ) else 0) - (if nonnegRHUSrc G a = v then 1 else 0)
def nonnegConstraintMatrix {n : ℕ} (G : SpanGraph n) :
    Matrix ((G.Edge ⊕ G.Edge) ⊕ Fin n) (Fin n) ℤ := fun a k => (if nonnegRHUDst G a = k.succ then (1 : ℤ) else 0) - (if nonnegRHUSrc G a = k.succ then 1 else 0)
def IsTotallyUnimodular {R C : Type} (M : Matrix R C ℤ) : Prop := ∀ (k : ℕ) (rows : Fin k → R) (cols : Fin k → C), (Matrix.submatrix M rows cols).det ∈ ({-1, 0, 1} : Set ℤ)
def signGateFiveEdgeGraph : SpanGraph 4 where
  edges := {(0, 1), (1, 2), (2, 3), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl
def signGateFalseRefusalUnits (e : signGateFiveEdgeGraph.Edge) : ℕ := if e.1 = (0, 4) then 1000000 else if e.1 = (0, 3) then 1000 else 1
def signGateFalseRefusalObs (e : signGateFiveEdgeGraph.Edge) : ℤ := if e.1 = (0, 4) then 10000000
  else if e.1 = (0, 3) then 10200000
  else 3400000
def signGateCycleInconsistentObs (e : signGateFiveEdgeGraph.Edge) : ℤ := if e.1 = (0, 4) then 15000
  else if e.1 = (0, 3) then 10000
  else 1000
def signGateMonoGraph : SpanGraph 4 where
  edges := {(0, 1), (0, 2), (0, 3), (0, 4)}
  src_lt_dst := of_decide_eq_true rfl
  mem_eFY := of_decide_eq_true rfl
def signGateMonoObs (e : signGateMonoGraph.Edge) : ℤ := if e.1 = (0, 1) then 0
  else if e.1 = (0, 2) then 1500000
  else if e.1 = (0, 3) then 1000000
  else 2000000
def inferredScale (B K : ℕ) (v : ℤ) : ℕ := (Finset.univ.filter fun k : Fin (K + 1) => ((B ^ k.val : ℕ) : ℤ) ∣ v).sup'
    ⟨⟨0, Nat.succ_pos K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pow_zero B).symm ▸ one_dvd v⟩⟩
    (fun k => B ^ k.val)
def simBK (B K : ℕ) (a b : ℤ) : Prop :=
  let u : ℤ := (max (inferredScale B K a) (inferredScale B K b) : ℕ)
  Int.ediv (2 * a + u) (2 * u) = Int.ediv (2 * b + u) (2 * u)
noncomputable def maxPosDrift (B K : ℕ) : ℝ := if 4 ≤ B then 3 - 2 / ((B ^ K : ℕ) : ℝ)
  else if 2 ≤ K then 4
  else 2
def greedyInsert {L : Type} [DecidableEq L] (adj : L → L → Prop) [DecidableRel adj] :
    List (Finset L) → L → List (Finset L)
  | [], t => [{t}]
  | C :: rest, t => if ∀ v ∈ C, adj t v then insert t C :: rest
    else C :: greedyInsert adj rest t
def greedyCliquePartition {L : Type} [DecidableEq L] (adj : L → L → Prop) [DecidableRel adj]
    (σ : List L) : Finset (Finset L) := (σ.foldl (greedyInsert adj) []).toFinset
def IsClusterGraph {L : Type} (adj : L → L → Prop) : Prop := ∀ a b c : L, adj a b → adj b c → a ≠ c → adj a c
def tagCompatAdj {L S : Type} [DecidableEq S] (B K s : ℕ)
    (spans : L → Finset S) (val : L → S → ℤ) (t₁ t₂ : L) : Prop := t₁ ≠ t₂ ∧ s ≤ (spans t₁ ∩ spans t₂).card ∧ ∀ sp ∈ spans t₁ ∩ spans t₂, simBK B K (val t₁ sp) (val t₂ sp)
/-- Theorem 1 (Foundational). -/
theorem unbiased_flow_correspondence_and_unconstrained_minimax
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 < ε e) (r : Fin n) :
    (∀ α : G.Edge → ℝ, IsUnbiased G r α ↔ IsUnitFlow G r.castSucc r.succ α) ∧ (∀ α : G.Edge → ℝ, IsUnbiased G r α →
      worstCaseErr G ε r (linEst α) = ENNReal.ofReal (weightedL1 ε α)) ∧ (∀ α : Fin n → G.Edge → ℝ, IsConservedLin G α ↔
        ∀ e : G.Edge, (∑ s : Fin n, α s e) = if e = G.eFY then 1 else 0) ∧ ((∃ α : G.Edge → ℝ, IsUnbiased G r α ∧ weightedL1 ε α = undirDist G ε r.castSucc r.succ) ∧
      (∀ α : G.Edge → ℝ, IsUnbiased G r α → undirDist G ε r.castSucc r.succ ≤ weightedL1 ε α) ∧ (optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
        Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
          (fun s : Fin n => undirDist G ε s.castSucc s.succ)) ∧ (∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ, p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ) ∧
      (∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ, p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        IsUnbiased G r (undirWalkFlow p) ∧ weightedL1 ε (undirWalkFlow p) = undirDist G ε r.castSucc r.succ)) := by
  sorry
/-- Theorem 2 (Foundational). -/
theorem chebyshev_radius_and_nonlinear_minimax
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 < ε e) :
    (∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε ↔ ¬ HasNegDirCycle (bidirSrc G) (bidirDst G) (bidirWeight ε y)) ∧ (∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
      {x : ℝ | ∃ q ∈ FeasibleFlowPolytope G ε y, q r = x} = Set.Icc
          (-dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc)
          (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ) ∧ (⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |chebEst G ε y r - q r|) = ENNReal.ofReal (chebRadius G ε y r) ∧ (⨅ c : ℝ, ⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |c - q r|) = ENNReal.ofReal (chebRadius G ε y r)) ∧ ((∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
        chebRadius G ε y r ≤ undirDist G ε r.castSucc r.succ) ∧ (0 : G.Edge → ℝ) ∈ ConsistentObs G ε ∧ ∀ r : Fin n, chebRadius G ε 0 r = undirDist G ε r.castSucc r.succ) ∧
    (∀ r : Fin n, (⨅ qHat : (G.Edge → ℝ) → ℝ, worstCaseErr G ε r qHat) = ENNReal.ofReal (undirDist G ε r.castSucc r.succ) ∧
      (∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ, p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ) ∧
      (∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ, p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        worstCaseErr G ε r (linEst (undirWalkFlow p)) = ENNReal.ofReal (undirDist G ε r.castSucc r.succ))) := by
  sorry
/-- Theorem 3 (Universal Lower Bounds & Existence of Conserved Optima). -/
theorem universal_lower_bounds_and_conserved_optima_existence
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e) :
    ((∃ T : Finset G.Edge, IsFYSpanningTree G T) ∧ (∀ T : Finset G.Edge, IsFYSpanningTree G T → IsFeasibleInt G (treeFlowEst G T) ∧
        (∀ (r : Fin n) (e : G.Edge), treeFlowEst G T r e ∈ ({-1, 0, 1} : Set ℤ)) ∧ maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε (fun r e => (treeFlowEst G T r e : ℝ)) =
          treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T) ∧ (∃ T : Finset G.Edge, IsFYSpanningTree G T ∧ treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T =
          optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ ((∀ e : G.Edge, 0 < ε e) → (∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧
          maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε α = optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ (∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
          maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε (fun r e => (β r e : ℝ)) = optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)))) ∧
    (∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α → ε G.eFY ≤ (∑ r : Fin n, ε G.eFY * |α r G.eFY|) ∧ ∀ r : Fin n,
        IsUnitFlowOn (contractedSrc G (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          (contractedDst G (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)
          (fun e : G.NonFYEdge => α r e.1) ∧ 0 ≤ contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ) ∧ ((∀ e : G.Edge, 0 < ε e) → 0 < contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) ∧ contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ) ≤ ∑ e : G.NonFYEdge, ε e.1 * |α r e.1|) ∧ max (optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
      ((ε G.eFY + ∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) / (n : ℝ)) ≤ optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) := by
  sorry
/-- Theorem 4 (Main Theorem A). -/
theorem contracted_mst_upper_bound_and_separation
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e)
    (T' : Finset G.NonFYEdge)
    (hMST : IsContractedMST G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T') :
    (0 ≤ deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      IsFYSpanningTree G (liftContractedTree G T') ∧ (∑ e ∈ T', ε e.1) ≤ (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) - deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) - deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ ((n : ℝ) - 1) / (n : ℝ) *
          (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ))) ∧ ((∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α → optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (liftContractedTree G T') ∧ treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (liftContractedTree G T') ≤
          ε G.eFY + ∑ e ∈ T', ε e.1 ∧ ε G.eFY + ∑ e ∈ T', ε e.1 ≤ (∑ r : Fin n, weightedL1 ε (α r)) - deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        (∑ r : Fin n, weightedL1 ε (α r)) - deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ (n : ℝ) * maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε α -
            deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ ε G.eFY + ∑ e ∈ T', ε e.1 ∧ ε G.eFY + ∑ e ∈ T', ε e.1 ≤ (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ ((∀ e : G.Edge, 0 < ε e) → 0 < deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) < (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
    (unicyclicFiveEdgeGraph.IsConnected ∧ optInt unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (Nat.zero_lt_succ 3) = 6 ∧
      optTree unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (Nat.zero_lt_succ 3) = 7) := by
  sorry
/-- Theorem 5 (Main Theorem B). -/
theorem cycle_sharpness_and_nonlinear_conserved_bound
    (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 < M) :
    ((cycleSpanGraph n hn).IsConnected ∧ optInt (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = M + ((n : ℝ) - 1) ∧
      optTree (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = M + ((n : ℝ) - 1)) ∧
    (optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ∧
      IsFeasibleFrac (cycleSpanGraph n hn) (cycleEqualSplit n hn) ∧ maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (cycleWeights n hn M)
          (cycleEqualSplit n hn) = (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ∧ (∀ α : Fin n → (cycleSpanGraph n hn).Edge → ℝ, IsFeasibleFrac (cycleSpanGraph n hn) α →
        maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (cycleWeights n hn M) α = (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) → α = cycleEqualSplit n hn) ∧
      (∀ qHat : ((cycleSpanGraph n hn).Edge → ℝ) → Fin n → ℝ, (∀ y ∈ ConsistentObs (cycleSpanGraph n hn) (cycleWeights n hn M),
          (∑ r : Fin n, qHat y r) = y (cycleSpanGraph n hn).eFY) → ENNReal.ofReal ((M + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ≤ Finset.univ.sup'
            ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
            (fun r : Fin n => worstCaseErr (cycleSpanGraph n hn) (cycleWeights n hn M) r (fun y => qHat y r)))) ∧
    (sSup {R : ℝ | ∃ (G : SpanGraph n) (hG : G.IsConnected) (ε : G.Edge → ℝ)
        (hε : ∀ e, 0 < ε e), R = optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)} = (n : ℝ) ∧
      sSup {R : ℝ | ∃ (G : SpanGraph n) (hG : G.IsConnected) (ε : G.Edge → ℝ)
        (hε : ∀ e, 0 < ε e), R = optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)} = (n : ℝ) ∧
      optInt (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = (n : ℝ) ∧ optTree (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = (n : ℝ)) := by
  sorry
/-- Theorem 6 (Exact Price of Full-Year Conservation Dichotomy). -/
theorem price_of_conservation_dichotomy
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε₀ : G.NonFYEdge → ℝ) (hε₀ : ∀ e : G.NonFYEdge, 0 < ε₀ e) :
    ((G.IsConnectedWithoutFY → (∀ M : ℝ, 0 < M → optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ Finset.univ.sup'
              ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
              (fun r : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) r.castSucc r.succ) ∧ M / (n : ℝ) ≤
            optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ Tendsto (fun M : ℝ =>
          optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          atTop atTop) ∧ (¬ G.IsConnectedWithoutFY → (∀ M : ℝ, 0 < M → M ≤ optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        (∀ T : Finset G.Edge, IsFYSpanningTree G T → ∀ M : ℝ, 0 < M → optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
            optTree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ optTree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
            M + ∑ e ∈ T.erase G.eFY, withFYWeight G ε₀ 1 e) ∧ Tendsto (fun M : ℝ => optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
            optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          atTop (nhds 1))) ∧ ((∀ M : ℝ, 0 < M → optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = 1 ∧ optFrac (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = M / (n : ℝ) + 2 - 2 / (n : ℝ)) ∧ optFrac (cycleSpanGraph 4 (Nat.le_add_left 2 2))
          (cycleWeights 4 (Nat.le_add_left 2 2) 1000) (Nat.zero_lt_succ 3) / optFree (cycleSpanGraph 4 (Nat.le_add_left 2 2))
          (cycleWeights 4 (Nat.le_add_left 2 2) 1000) (Nat.zero_lt_succ 3) = 503 / 2 ∧ Tendsto (fun M : ℝ => optFrac (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) / optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 2 / (n : ℝ)))) := by
  sorry
/-- Theorem 7 (Cut-Edge Collapse Criterion & Exact Semiannual-Relief Certificate). -/
theorem cut_edge_collapse_and_semiannual_relief
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e) :
    ((¬ G.IsConnectedWithoutFY → G.ReachableWithoutFY 0 0 ∧ ¬ G.ReachableWithoutFY 0 (Fin.last n) ∧ (∀ (r : Fin n) (α : G.Edge → ℝ), IsUnbiased G r α →
          (G.ReachableWithoutFY 0 r.castSucc ∧ ¬ G.ReachableWithoutFY 0 r.succ → α G.eFY = 1) ∧
          (¬ G.ReachableWithoutFY 0 r.castSucc ∧ G.ReachableWithoutFY 0 r.succ → α G.eFY = -1) ∧
          ((G.ReachableWithoutFY 0 r.castSucc ↔ G.ReachableWithoutFY 0 r.succ) → α G.eFY = 0)) ∧ (∃ r : Fin n, ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 1) ∧
        ε G.eFY ≤ optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧ ((∀ e : G.Edge, 0 < ε e) → ε G.eFY < optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧ ((∀ e : G.Edge, e.1.2 = Fin.last n → e = G.eFY) →
        (∀ α : G.Edge → ℝ, IsUnbiased G ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ α → α G.eFY = 1) ∧
        (∀ r : Fin n, r.val + 1 < n → ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 0) ∧ ε G.eFY + undirDistWithoutFY G ε 0
            ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩ ≤ optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))) ∧ (baseQuarterlyGraph.IsConnected ∧
      (∀ e : baseQuarterlyGraph.Edge, e.1.2 = Fin.last 4 → e = baseQuarterlyGraph.eFY) ∧
      greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, Nat.lt_succ_self 3⟩ = some 1000000 ∧ optFree baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optFrac baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧ optInt baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optTree baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧ reliefQuarterlyGraph.IsConnected ∧ reliefQuarterlyGraph.IsConnectedWithoutFY ∧
      optFree reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 1000 ∧ optInt reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optTree reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧ optFrac reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) =
        (50450800 : ℝ) / 401) := by
  sorry
/-- Theorem 8 (Exact Symbolic Worst-Case Suboptimality & Incompleteness of Greedy Cumulative-Prefix Derivation). -/
theorem greedy_prefix_suboptimality_and_incompleteness
    (n : ℕ) (εMin εMax : ℝ) (hεMin : 0 < εMin) (hε : εMin ≤ εMax) :
    (∀ hn3 : 3 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one)⟩
      let ε1 : (prefixFinalWitnessGraph n hn3).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixFinalWitnessEps n hn3 εMin εMax else fun _e => εMin
      (∀ (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (vLast, Fin.last n) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ), greedyPrefixErr G ε rLast = some err →
        err / undirDist G ε vLast (Fin.last n) ≤ max 1 ((εMax / εMin + 1) / 3)) ∧ ((prefixFinalWitnessGraph n hn3).IsConnected ∧
        IsPrefixQuarterGraph (prefixFinalWitnessGraph n hn3) ∧ (vLast, Fin.last n) ∉ (prefixFinalWitnessGraph n hn3).edges ∧ (∀ e, εMin ≤ ε1 e ∧ ε1 e ≤ εMax) ∧ ∃ err : ℝ,
          greedyPrefixErr (prefixFinalWitnessGraph n hn3) ε1 rLast = some err ∧ err / undirDist (prefixFinalWitnessGraph n hn3) ε1 vLast (Fin.last n) =
            max 1 ((εMax / εMin + 1) / 3))) ∧ (∀ hn4 : 4 ≤ n,
      let r2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hn4⟩
      let ε2 : (prefixMidWitnessGraph n hn4).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixMidWitnessEps n hn4 εMin εMax else fun _e => εMin
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ), greedyPrefixErr G ε r = some err → err / undirDist G ε r.castSucc r.succ ≤ max 1 ((εMax / εMin) / 2)) ∧
      ((prefixMidWitnessGraph n hn4).IsConnected ∧ IsPrefixQuarterGraph (prefixMidWitnessGraph n hn4) ∧ (r2.castSucc, r2.succ) ∉ (prefixMidWitnessGraph n hn4).edges ∧
        (∀ e, εMin ≤ ε2 e ∧ ε2 e ≤ εMax) ∧ ∃ err : ℝ, greedyPrefixErr (prefixMidWitnessGraph n hn4) ε2 r2 = some err ∧
          err / undirDist (prefixMidWitnessGraph n hn4) ε2 r2.castSucc r2.succ = max 1 ((εMax / εMin) / 2))) ∧ (∀ hn3 : 3 ≤ n,
      let hn2 : 2 ≤ n := Nat.le_trans (Nat.le_succ 2) hn3
      (suffixStarGraph n hn2).IsConnected ∧ ∀ r : Fin n, r.val + 1 < n → (r.castSucc, r.succ) ∉ (suffixStarGraph n hn2).edges ∧ (∃ α : (suffixStarGraph n hn2).Edge → ℝ,
          IsUnbiased (suffixStarGraph n hn2) r α ∧ ∀ e : (suffixStarGraph n hn2).Edge, α e = (if e.1 = (r.castSucc, Fin.last n) then (1 : ℝ) else 0) -
                  (if e.1 = (r.succ, Fin.last n) then 1 else 0)) ∧ greedyPrefixEdges (suffixStarGraph n hn2) r = none) ∧ (∀ hn4 : 4 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one)⟩
      let ε3 : (generalPrefixWitnessGraph n hn4).Edge → ℝ :=
        generalPrefixWitnessEps n hn4 εMin εMax
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ), greedyPrefixErr G ε r = some err → err / undirDist G ε r.castSucc r.succ ≤ ((n : ℝ) / 2) * (εMax / εMin)) ∧
      ((generalPrefixWitnessGraph n hn4).IsConnected ∧ (vLast, Fin.last n) ∉ (generalPrefixWitnessGraph n hn4).edges ∧ (∀ e, εMin ≤ ε3 e ∧ ε3 e ≤ εMax) ∧ ∃ err : ℝ,
          greedyPrefixErr (generalPrefixWitnessGraph n hn4) ε3 rLast = some err ∧ err / undirDist (generalPrefixWitnessGraph n hn4) ε3 vLast (Fin.last n) =
            ((n : ℝ) / 2) * (εMax / εMin))) := by
  sorry
/-- Theorem 9 (Exact Half-Open Round-Half-Up Integer Cycle Consistency). -/
theorem half_open_round_half_up_cycle_consistency
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (u : G.Edge → ℕ) (hu : ∀ e : G.Edge, 1 ≤ u e)
    (y : G.Edge → ℤ) (hy : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)) :
    ((∀ (m : ℕ), 1 ≤ m → ∀ x : ℤ, Int.ediv (x + ((m / 2 : ℕ) : ℤ)) (m : ℤ) = Int.floor ((x : ℚ) / (m : ℚ) + 1 / 2)) ∧
      ((∃ q : Fin n → ℤ, ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔ ∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
          bwdYSum y c.arcs - fwdYSum y c.arcs ≤ fwdBSum u c.arcs + bwdASum u c.arcs)) ∧ (∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
      ((c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum - ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) =
        ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _e => false)) : ℕ) : ℝ) + (1 / 2 : ℝ) * ((c.arcs.countP fun a => decide (u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) ∧
      (0 < (c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum - ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) ↔ (∃ a ∈ c.arcs,
          Sum.elim (fun e => (2 ≤ u e ∧ u e % 2 = 0) ∨ u e % 2 = 1)
            (fun e => u e % 2 = 1) a)) ∧ ((c.arcs.map fun a => if u (Sum.elim id id a) = 1 then (0 : ℝ) else ((u (Sum.elim id id a) : ℝ) / 2)).sum -
          ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) = ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _e => false)) : ℕ) : ℝ) + (1 / 2 : ℝ) * ((c.arcs.countP fun a => decide (3 ≤ u (Sum.elim id id a) ∧ u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ))) ∧
    (∀ y5 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge → ℤ, (∀ e, ((quarterlyMixedUnits e : ℤ) ∣ y5 e)) →
      let e1 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge :=
        cycleAtomicEdge 4 (Nat.le_add_left 2 2) 0
      let e2 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge :=
        cycleAtomicEdge 4 (Nat.le_add_left 2 2) 1
      let e3 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge :=
        cycleAtomicEdge 4 (Nat.le_add_left 2 2) 2
      let e4 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge :=
        cycleAtomicEdge 4 (Nat.le_add_left 2 2) 3
      let eF : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge :=
        (cycleSpanGraph 4 (Nat.le_add_left 2 2)).eFY
      (∃ q : Fin 4 → ℤ, ∀ e, roundHalfUp (quarterlyMixedUnits e) (intSpanVal q e.1) = y5 e) ↔ (-1000 : ℤ) ≤ y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ∧
        y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ≤ 998) := by
  sorry
/-- Theorem 10 (Non-Negative Integer Flow Consistency & Failure Modes of Naive Sign-Gate Checking). -/
theorem nonneg_integer_consistency_and_sign_gate_failures
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (u : G.Edge → ℕ) (hu : ∀ e : G.Edge, 1 ≤ u e)
    (y : G.Edge → ℤ) (hy : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)) :
    (IsTotallyUnimodular (nonnegFullConstraintMatrix G) ∧ IsTotallyUnimodular (nonnegConstraintMatrix G) ∧
      (∀ a k, nonnegConstraintMatrix G a k = nonnegFullConstraintMatrix G a k.succ) ∧ ((∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
          ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔ ¬ HasNegIntDirCycle (nonnegRHUSrc G) (nonnegRHUDst G) (nonnegRHUWeight u y))) ∧ ((∀ h0 : ((0 : Fin (n + 1)),
        (⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩ : Fin (n + 1))) ∈ G.edges, (∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
          ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) → -((((u G.eFY - 1) / 2 : ℕ) : ℤ) +
            ((u ⟨(0, ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩), h0⟩ / 2 : ℕ) : ℤ)) ≤
          y G.eFY - y ⟨(0, ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩), h0⟩) ∧ signGateFiveEdgeGraph.IsConnected ∧
      (let qFR : Fin 4 → ℤ := ![3400000, 3400000, 3400000, 200000];
        (∀ r : Fin 4, 0 ≤ qFR r) ∧ ∀ e : signGateFiveEdgeGraph.Edge, roundHalfUp (signGateFalseRefusalUnits e) (intSpanVal qFR e.1) = signGateFalseRefusalObs e) ∧
      signGateFalseRefusalObs signGateFiveEdgeGraph.eFY - signGateFalseRefusalObs ⟨(0, 3), of_decide_eq_true rfl⟩ = -200000) ∧
    ((signGateCycleInconsistentObs signGateFiveEdgeGraph.eFY - signGateCycleInconsistentObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 5000 ∧
      (DirWalk.cons (src := nonnegRHUSrc signGateFiveEdgeGraph)
          (dst := nonnegRHUDst signGateFiveEdgeGraph)
          (Sum.inl (Sum.inl ⟨(0, 1), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inl (Sum.inl ⟨(1, 2), of_decide_eq_true rfl⟩)) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inl ⟨(2, 3), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
              (DirWalk.nil 0))))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateCycleInconsistentObs) = -7000 ∧ ¬ ∃ q : Fin 4 → ℤ, ∀ e : signGateFiveEdgeGraph.Edge,
        roundHalfUp 1 (intSpanVal q e.1) = signGateCycleInconsistentObs e) ∧ signGateMonoGraph.IsConnected ∧ signGateMonoObs signGateMonoGraph.eFY -
        signGateMonoObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 1000000 ∧
      (let qMono : Fin 4 → ℤ := ![0, 1500000, -500000, 1000000];
        ∀ e : signGateMonoGraph.Edge, roundHalfUp 1 (intSpanVal qMono e.1) = signGateMonoObs e) ∧ (DirWalk.cons (src := nonnegRHUSrc signGateMonoGraph)
          (dst := nonnegRHUDst signGateMonoGraph)
          (Sum.inl (Sum.inl ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inr ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 2), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.nil 0)))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateMonoObs) = -500000 ∧ ¬ ∃ q : Fin 4 → ℤ, (∀ r : Fin 4, 0 ≤ q r) ∧ ∀ e : signGateMonoGraph.Edge,
          roundHalfUp 1 (intSpanVal q e.1) = signGateMonoObs e) := by
  sorry
/-- Theorem 11 (Exact Multi-Scale Tolerance-Graph Transitivity Dichotomy, Zero Absorption, and Maximum 2-Step Positive Drift). -/
theorem multiscale_tolerance_transitivity_and_drift
    (B K : ℕ) (hB : 2 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) :
    ((∀ a : ℤ, simBK B K a a) ∧ (∀ a b : ℤ, simBK B K a b → simBK B K b a) ∧ ((∀ a b c : ℤ, simBK B K a b → simBK B K b c → simBK B K a c) ↔ (B = 2 ∧ K = 1)) ∧
      (B = 2 ∧ K = 1 → ∀ a b : ℤ, simBK B K a b ↔ Int.ediv (a + 1) 2 = Int.ediv (b + 1) 2)) ∧ ((∀ x : ℤ, simBK B K 0 x ↔
        -(((B ^ K / 2 : ℕ) : ℤ)) ≤ x ∧ x ≤ (((B ^ K / 2 : ℕ) : ℤ) - 1)) ∧ (6 ≤ B ^ K → simBK B K 1 0 ∧ simBK B K 0 (((B ^ K / 2 : ℕ) : ℤ) - 1) ∧
        ¬ simBK B K 1 (((B ^ K / 2 : ℕ) : ℤ) - 1) ∧ (2 : ℝ) ≤ ((((B ^ K / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ))) ∧
    ((∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → simBK B K a b → simBK B K b c → (c : ℝ) / (a : ℝ) ≤ maxPosDrift B K) ∧ (sSup {r : ℝ | ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        simBK B K a b ∧ simBK B K b c ∧ r = (c : ℝ) / (a : ℝ)} = maxPosDrift B K) ∧ (4 ≤ B →
        let U := B ^ K
        let a : ℤ := ((U / 2 : ℕ) : ℤ)
        let b : ℤ := (U : ℤ)
        let c : ℤ := ((3 * U / 2 - 1 : ℕ) : ℤ)
        0 < a ∧ 0 < b ∧ 0 < c ∧ simBK B K a b ∧ simBK B K b c ∧ ¬ simBK B K a c ∧ (c : ℝ) / (a : ℝ) = 3 - 2 / (U : ℝ)) ∧ (B = 2 ∧ 2 ≤ K →
        simBK B K 1 2 ∧ simBK B K 2 4 ∧ ¬ simBK B K 1 4 ∧ (4 : ℝ) / 1 = 4) ∧ (B = 2 ∧ K = 1 → simBK B K 1 2 ∧ simBK B K 2 2 ∧ (2 : ℝ) / 1 = 2)) := by
  sorry
/-- Theorem 12 (Order-Dependence Characterization of Greedy Clique Tag Partitioning). -/
theorem greedy_clique_partition_cluster_characterization
    (L : Type) [Fintype L] [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj]
    (hirr : ∀ x : L, ¬ adj x x) (hsym : ∀ x y : L, adj x y → adj y x)
    (B K s : ℕ) (hB : 2 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) (hs : 1 ≤ s) :
    ((∀ σ₁ σ₂ : List L, (σ₁.Nodup ∧ ∀ x : L, x ∈ σ₁) → (σ₂.Nodup ∧ ∀ x : L, x ∈ σ₂) → greedyCliquePartition adj σ₁ = greedyCliquePartition adj σ₂) ↔ IsClusterGraph adj) ∧ (4 ≤ B →
      let U := B ^ K
      let vals : Fin 3 → Fin s → ℤ := fun t _ =>
        if t = 0 then ((U / 2 : ℕ) : ℤ)
        else if t = 1 then (U : ℤ)
        else ((3 * U / 2 - 1 : ℕ) : ℤ)
      let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
      H 0 1 ∧ H 1 2 ∧ ¬ H 0 2 ∧ (∀ [DecidableRel H], greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) ∧ greedyCliquePartition H [0, 1, 2] ≠ greedyCliquePartition H [2, 1, 0]) ∧
      (((3 * U / 2 - 1 : ℕ) : ℝ) / ((U / 2 : ℕ) : ℝ) = 3 - 2 / (U : ℝ))) ∧ (6 ≤ B ^ K →
      let U := B ^ K
      let vals : Fin 3 → Fin s → ℤ := fun t _ =>
        if t = 0 then 1
        else if t = 1 then 0
        else (((U / 2 : ℕ) : ℤ) - 1)
      let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
      H 0 1 ∧ H 1 2 ∧ ¬ H 0 2 ∧ (∀ [DecidableRel H], greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) ∧ greedyCliquePartition H [0, 1, 2] ≠ greedyCliquePartition H [2, 1, 0]) ∧
      (((((U / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ) = ((U : ℕ) : ℝ) / 2 - 1)) := by
  sorry
end IntervalFlowRoundingGap
