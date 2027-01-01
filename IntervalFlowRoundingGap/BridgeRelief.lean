/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.FlowOpt

/-!
# Bridge Cut-Edge Collapse Criterion and Exact Semiannual-Relief Certificate
(`IntervalFlowRoundingGap.BridgeRelief`)

Proves Compared Theorem 7:
- `bridge_cut_identity` and `bridge_optFree_gt`: when `eFY` is a bridge of connected `G` (`n ≥ 2`),
  every unbiased linear estimator `α` of a period has `α eFY` forced to the signed cut-crossing value
  (`1` if the period goes from the side of `0` to the side of `n`, `-1` if it goes back, `0` if it
  does not cross), and `ε eFY < optFree` if `ε > 0` on every edge.
- `deg_last_one_bounds`: if `eFY` is the only edge at `n` (`G` connected, `n ≥ 2`, `ε ≥ 0`), then
  `ε eFY + dist_{G \ {eFY}}(0, n - 1) ≤ optFree`.
- `cut_edge_collapse_and_semiannual_relief` (Theorem 7): combines the general bridge criterion with
  the exact quarterly witness `baseQuarterlyGraph` (`501,000` across all 4 optima vs `1,000,000`
  greedy prefix) and `reliefQuarterlyGraph` (`optFree = 1,000`, `optInt = optTree = 501,000`,
  `optFrac = 50,450,800 / 401` via exact rational primal `Z` and dual `(λ, h, P)` certificates).
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. General Bridge Cut-Edge Collapse Lemmas -/

lemma bridge_cut_identity {n : ℕ} (_hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (hbridge : ¬ G.IsConnectedWithoutFY) :
    G.ReachableWithoutFY 0 0 ∧ ¬ G.ReachableWithoutFY 0 (Fin.last n) ∧
    (∀ (r : Fin n) (α : G.Edge → ℝ), IsUnbiased G r α →
      (G.ReachableWithoutFY 0 r.castSucc ∧ ¬ G.ReachableWithoutFY 0 r.succ → α G.eFY = 1) ∧
      (¬ G.ReachableWithoutFY 0 r.castSucc ∧ G.ReachableWithoutFY 0 r.succ → α G.eFY = -1) ∧
      ((G.ReachableWithoutFY 0 r.castSucc ↔ G.ReachableWithoutFY 0 r.succ) → α G.eFY = 0)) := by
  have h00 : G.ReachableWithoutFY 0 0 := undirReachable_refl _ _ _ 0
  -- If `0` reached `Fin.last n` in `G \ {eFY}`, then inserting `eFY` wouldn't change reachability,
  -- so `G \ {eFY}` would already be connected!
  have h0n_not : ¬ G.ReachableWithoutFY 0 (Fin.last n) := by
    intro h0n
    apply hbridge
    intro u v
    have huv := hconn u v
    have huniv_eq : insert G.eFY (Finset.univ.erase G.eFY) = (Finset.univ : Finset G.Edge) :=
      Finset.insert_erase (Finset.mem_univ G.eFY)
    rw [← huniv_eq, undirReachable_insert_iff] at huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact undirReachable_trans h1 (undirReachable_trans h0n h2)
    · exact undirReachable_trans h1 (undirReachable_trans (undirReachable_symm h0n) h2)
  refine ⟨h00, h0n_not, fun r α hunb => ?_⟩
  -- Define potential `φ v = 0` if `G.ReachableWithoutFY 0 v`, else `1`.
  -- Every non-FY edge has both endpoints in the same `G \ {eFY}`-component, so `φ (dst e) - φ (src e) = 0`!
  -- Only `eFY = (0, Fin.last n)` has `φ (dst eFY) - φ (src eFY) = 1 - 0 = 1`!
  let φ : Fin (n + 1) → ℝ := fun v =>
    open Classical in if G.ReachableWithoutFY 0 v then 0 else 1
  have hflow := (isUnbiased_iff_isUnitFlow G r α).mp hunb
  have htel := unitFlow_potential_sum (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    r.castSucc r.succ α hflow φ
  have hnonFY_zero : ∀ e : G.Edge, e ≠ G.eFY → φ e.1.2 - φ e.1.1 = 0 := by
    intro e hne
    have hedge : G.ReachableWithoutFY e.1.1 e.1.2 :=
      undirReachable_edge (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e⟩)
    have hiff : G.ReachableWithoutFY 0 e.1.1 ↔ G.ReachableWithoutFY 0 e.1.2 :=
      ⟨fun h => undirReachable_trans h hedge,
       fun h => undirReachable_trans h (undirReachable_symm hedge)⟩
    classical simp [φ, hiff]
  have hsum_eq : (∑ e : G.Edge, α e * (φ e.1.2 - φ e.1.1)) = α G.eFY := by
    rw [Finset.sum_eq_single G.eFY]
    · classical simp [φ, SpanGraph.eFY, h00, h0n_not]
    · intro e _ hne; rw [hnonFY_zero e hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ G.eFY) h
  rw [hsum_eq] at htel
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; classical simp [φ, h1, h2] at htel; linarith
  · rintro ⟨h1, h2⟩; classical simp [φ, h1, h2] at htel; linarith
  · intro hiff; classical simp [φ, hiff] at htel; linarith

lemma bridge_exists_crossing_period {n : ℕ} (_hn : 2 ≤ n) (G : SpanGraph n)
    (h0n_not : ¬ G.ReachableWithoutFY 0 (Fin.last n)) :
    ∃ r : Fin n, G.ReachableWithoutFY 0 r.castSucc ∧ ¬ G.ReachableWithoutFY 0 r.succ := by
  -- Induction on `k : ℕ`: if `0` does not reach `k` while `0` reaches `0`, there is a first step crossing out
  have haux : ∀ k : ℕ, (hk : k ≤ n) → ¬ G.ReachableWithoutFY 0 ⟨k, by omega⟩ →
      ∃ r : Fin n, G.ReachableWithoutFY 0 r.castSucc ∧ ¬ G.ReachableWithoutFY 0 r.succ := by
    intro k
    induction k with
    | zero => intro _ h0; exact absurd (undirReachable_refl _ _ _ 0) h0
    | succ m ih =>
      intro hm hnot
      by_cases hprev : G.ReachableWithoutFY 0 ⟨m, by omega⟩
      · refine ⟨⟨m, by omega⟩, hprev, ?_⟩
        simpa [Fin.succ] using hnot
      · exact ih (by omega) hprev
  exact haux n le_rfl (by simpa [Fin.last] using h0n_not)

lemma bridge_optFree_gt {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 < ε e) (hbridge : ¬ G.IsConnectedWithoutFY) :
    (∃ r : Fin n, ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 1) ∧
    ε G.eFY < optFree G ε (by omega) := by
  have hεnn : ∀ e, 0 ≤ ε e := fun e => le_of_lt (hε e)
  obtain ⟨_, h0n_not, hcut⟩ := bridge_cut_identity hn G hconn hbridge
  obtain ⟨r0, hr0_in, hr0_out⟩ := bridge_exists_crossing_period hn G h0n_not
  have hforce : ∀ α : G.Edge → ℝ, IsUnbiased G r0 α → α G.eFY = 1 :=
    fun α hunb => (hcut r0 α hunb).1 ⟨hr0_in, hr0_out⟩
  refine ⟨⟨r0, hforce⟩, ?_⟩
  obtain ⟨⟨α0, hunb0, hα0_eq⟩, _⟩ := exists_unbiased_shortest_path G hconn ε hεnn r0
  have hfy1 : α0 G.eFY = 1 := hforce α0 hunb0
  -- By `contracted_unitFlow_of_unbiased`, non-FY edges carry strictly positive cost `≥ contractedDist > 0`!
  have hnonfy_pos : 0 < ∑ e : G.NonFYEdge, ε e.1 * |α0 e.1| := by
    have hcd_pos : 0 < contractedDist G ε (by omega)
        (contractMap (by omega) r0.castSucc) (contractMap (by omega) r0.succ) :=
      undirDistOn_pos (contractedSrc G (by omega)) (contractedDst G (by omega))
        (fun e => ε e.1) (fun e => hε e.1) Finset.univ
        (contracted_connected (by omega) G hconn _ _) (contractMap_adj_ne hn r0)
    have hcd_le := undirDistOn_le_unitFlow_weightedL1 (contractedSrc G (by omega))
      (contractedDst G (by omega)) (fun e => ε e.1) (fun e => hεnn e.1)
      (contracted_connected (by omega) G hconn)
      (contractMap (by omega) r0.castSucc) (contractMap (by omega) r0.succ)
      (fun e => α0 e.1) (contracted_unitFlow_of_unbiased hn G r0 α0 hunb0)
    unfold contractedDist at hcd_pos
    linarith
  have hsplit : weightedL1 ε α0 = ε G.eFY * |α0 G.eFY| + ∑ e : G.NonFYEdge, ε e.1 * |α0 e.1| := by
    unfold weightedL1
    have h2 := sum_nonFY_eq_sum_erase G (fun e => ε e * |α0 e|)
    rw [h2]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ G.eFY)).symm
  have hlt_dist : ε G.eFY < undirDist G ε r0.castSucc r0.succ := by
    rw [← hα0_eq, hsplit, hfy1, abs_one, mul_one]
    linarith
  rw [optFree_eq_sup_undirDist (by omega) G hconn ε hεnn]
  exact lt_of_lt_of_le hlt_dist (Finset.le_sup' (fun s : Fin n => undirDist G ε s.castSucc s.succ)
    (Finset.mem_univ r0))

lemma deg_last_one_bounds {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e)
    (hdeg : ∀ e : G.Edge, e.1.2 = Fin.last n → e = G.eFY) :
    (∀ α : G.Edge → ℝ, IsUnbiased G ⟨n - 1, by omega⟩ α → α G.eFY = 1) ∧
    (∀ r : Fin n, r.val + 1 < n → ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 0) ∧
    ε G.eFY + undirDistWithoutFY G ε 0 ⟨n - 1, by omega⟩ ≤ optFree G ε (by omega) := by
  have hεnn : ∀ e, 0 ≤ ε e := hε
  -- No edge has `src = Fin.last n` (since `src < dst`) and only `eFY` has `dst = Fin.last n`
  have hno_src_last : ∀ e : G.Edge, e.1.1 ≠ Fin.last n := by
    intro e h
    have hlt := G.src_lt_dst e.1 e.2
    rw [h] at hlt
    exact not_lt_of_ge (Fin.le_last e.1.2) hlt
  have hflow_last : ∀ (r : Fin n) (α : G.Edge → ℝ), IsUnbiased G r α →
      α G.eFY = if r.succ = Fin.last n then 1 else 0 := by
    intro r α hunb
    have hfl := (isUnbiased_iff_isUnitFlow G r α).mp hunb (Fin.last n)
    have hsrc0 : (∑ e : G.Edge, if e.1.1 = Fin.last n then α e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => ite_eq_right_iff.mpr fun h => absurd h (hno_src_last e)
    have hdst : (∑ e : G.Edge, if e.1.2 = Fin.last n then α e else 0) = α G.eFY := by
      rw [Finset.sum_eq_single G.eFY]
      · simp [SpanGraph.eFY]
      · intro e _ hne
        have : e.1.2 ≠ Fin.last n := fun h => hne (hdeg e h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ G.eFY) h
    have hcast_ne : Fin.last n ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
    rw [hsrc0, hdst, ite_eq_right_iff.mpr (fun h => absurd h hcast_ne), zero_sub, zero_sub] at hfl
    have heq : (Fin.last n = r.succ) ↔ (r.succ = Fin.last n) := eq_comm
    simp only [heq] at hfl
    linarith
  have hlast_r : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
  have hpart_a : ∀ α : G.Edge → ℝ, IsUnbiased G ⟨n - 1, by omega⟩ α → α G.eFY = 1 := by
    intro α hunb; rw [hflow_last ⟨n - 1, by omega⟩ α hunb, hlast_r]; simp
  have hpart_b : ∀ r : Fin n, r.val + 1 < n → ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 0 := by
    intro r hr α hunb
    have hne : r.succ ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [hflow_last r α hunb, ite_eq_right_iff.mpr (fun h => absurd h hne)]
  -- For `undirDistWithoutFY G ε 0 (n - 1)`: take a shortest walk `p` in `G` from `n - 1` to `Fin.last n`.
  -- Since `deg(Fin.last n) = 1`, `p` must cross `eFY` at least once, and the prefix before the first
  -- crossing of `eFY` is a walk in `G \ {eFY}` from `n - 1` to `0`!
  have hdist_le : ε G.eFY + undirDistWithoutFY G ε 0 ⟨n - 1, by omega⟩ ≤
      undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) := by
    have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
    have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn Finset.univ
    have hnoW := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn
      (Finset.univ.erase G.eFY)
    obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno (hconn ⟨n - 1, by omega⟩ (Fin.last n))).1
    -- Split `q` at the first arc that hits `Fin.last n` (which must be `eFY` from `0` to `Fin.last n`!)
    have hsplit : ∀ {u v : Fin (n + 1)}
        (w : DirWalk
          (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
            (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
            (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2)) u v),
        v = Fin.last n → u ≠ Fin.last n →
        ∃ w' : DirWalk
          (undirArcSrc (fun e : (Finset.univ.erase G.eFY) => e.1.1.1)
            (fun e : (Finset.univ.erase G.eFY) => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ.erase G.eFY) => e.1.1.1)
            (fun e : (Finset.univ.erase G.eFY) => e.1.1.2)) u 0,
          ε G.eFY + w'.weight (fun a => ε a.1.1) ≤ w.weight (fun a => ε a.1.1) := by
      intro u v w
      induction w with
      | nil _ => intro hv hu; exact absurd hv hu
      | @cons x y z a hs hd rest ih =>
        intro hz hu
        rcases a with ⟨⟨e, _⟩, b⟩
        by_cases heFY : e = G.eFY
        · subst heFY
          cases b <;> simp only [undirArcSrc, undirArcDst, SpanGraph.eFY] at hs hd
          · exact absurd hs.symm hu
          · subst hs
            have hrnn := undirWalk_weight_nonneg (fun e : (Finset.univ : Finset G.Edge) => ε e.1)
              (fun e => hεnn e.1) rest
            refine ⟨.nil 0, ?_⟩
            simp only [DirWalk.weight]; linarith
        · have hy_ne : y ≠ Fin.last n := by
            intro hyl
            cases b <;> simp only [undirArcDst] at hd
            · exact hno_src_last e (hd.trans hyl)
            · exact heFY (hdeg e (hd.trans hyl))
          obtain ⟨w', hw'⟩ := ih hz hy_ne
          have he_mem : e ∈ Finset.univ.erase G.eFY := Finset.mem_erase.mpr ⟨heFY, Finset.mem_univ e⟩
          cases b
          · refine ⟨.cons (⟨e, he_mem⟩, false) hs hd w', ?_⟩
            simp only [DirWalk.weight] at hw' ⊢; linarith
          · refine ⟨.cons (⟨e, he_mem⟩, true) hs hd w', ?_⟩
            simp only [DirWalk.weight] at hw' ⊢; linarith
    have hu_ne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    obtain ⟨w', hw'⟩ := hsplit q rfl hu_ne
    let hw'_rev := undirWalkReverse w'
    have hdist_w' : undirDistWithoutFY G ε 0 ⟨n - 1, by omega⟩ ≤ w'.weight (fun a => ε a.1.1) := by
      have h1 := dirDist_le_weight _ _ _ hnoW hw'_rev
      have hrev := undirWalkReverse_weight (fun e : (Finset.univ.erase G.eFY) => ε e.1) w'
      unfold undirDistWithoutFY undirDistOn
      exact h1.trans (le_of_eq hrev)
    unfold undirDist undirDistOn
    linarith
  have hopt_ge : ε G.eFY + undirDistWithoutFY G ε 0 ⟨n - 1, by omega⟩ ≤ optFree G ε (by omega) := by
    rw [optFree_eq_sup_undirDist (by omega) G hconn ε hεnn]
    have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
    have hsup := Finset.le_sup' (fun s : Fin n => undirDist G ε s.castSucc s.succ)
      (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
    rw [hcast, hlast_r] at hsup
    exact hdist_le.trans hsup
  exact ⟨hpart_a, hpart_b, hopt_ge⟩

/-! ### 2. Exact Quarterly Semiannual-Relief Witness (Theorem 7(2)) -/

private lemma baseQuarterly_props :
    baseQuarterlyGraph.IsConnected ∧
    (∀ e : baseQuarterlyGraph.Edge, e.1.2 = Fin.last 4 → e = baseQuarterlyGraph.eFY) ∧
    greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, by omega⟩ = some 1000000 ∧
    optFree baseQuarterlyGraph baseQuarterlyEps (by omega) = 501000 ∧
    optFrac baseQuarterlyGraph baseQuarterlyEps (by omega) = 501000 ∧
    optInt baseQuarterlyGraph baseQuarterlyEps (by omega) = 501000 ∧
    optTree baseQuarterlyGraph baseQuarterlyEps (by omega) = 501000 := by
  let e01 : baseQuarterlyGraph.Edge := ⟨(0, 1), by decide⟩
  let e12 : baseQuarterlyGraph.Edge := ⟨(1, 2), by decide⟩
  let e23 : baseQuarterlyGraph.Edge := ⟨(2, 3), by decide⟩
  let e02 : baseQuarterlyGraph.Edge := ⟨(0, 2), by decide⟩
  let e03 : baseQuarterlyGraph.Edge := ⟨(0, 3), by decide⟩
  let e04 : baseQuarterlyGraph.Edge := ⟨(0, 4), by decide⟩
  have heps_pos : ∀ e : baseQuarterlyGraph.Edge, 0 < baseQuarterlyEps e := by
    intro ⟨p, hp⟩; fin_cases hp <;> norm_num [baseQuarterlyEps]
  have heps_nn : ∀ e : baseQuarterlyGraph.Edge, 0 ≤ baseQuarterlyEps e :=
    fun e => le_of_lt (heps_pos e)
  have hconn : baseQuarterlyGraph.IsConnected := by
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact undirReachable_edge _ _ (Finset.mem_univ e01)
      · exact undirReachable_edge _ _ (Finset.mem_univ e02)
      · exact undirReachable_edge _ _ (Finset.mem_univ e03)
      · exact undirReachable_edge _ _ (Finset.mem_univ e04)
    intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
  have hdeg : ∀ e : baseQuarterlyGraph.Edge, e.1.2 = Fin.last 4 → e = baseQuarterlyGraph.eFY := by
    intro ⟨p, hp⟩ hlast
    fin_cases hp <;> first | rfl | (simp [Fin.last] at hlast)
  have hgreedy : greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, by omega⟩ = some 1000000 := by
    have hge : greedyPrefixEdges baseQuarterlyGraph ⟨3, by omega⟩ = some [e04, e03] := by decide
    unfold greedyPrefixErr
    rw [hge]
    simp [baseQuarterlyEps, e04, e03]
    norm_num
  -- Lower bound: `501000 ≤ optFree` via `deg_last_one_bounds`!
  have hdist03 : 1000 ≤ undirDistWithoutFY baseQuarterlyGraph baseQuarterlyEps 0 3 := by
    have : Fintype (Finset.univ.erase baseQuarterlyGraph.eFY : Finset baseQuarterlyGraph.Edge) :=
      Finset.fintypeCoeSort _
    have hnoW := undir_noNegCycle (fun e : baseQuarterlyGraph.Edge => e.1.1)
      (fun e => e.1.2) baseQuarterlyEps heps_nn (Finset.univ.erase baseQuarterlyGraph.eFY)
    have hreach03 : baseQuarterlyGraph.ReachableWithoutFY 0 3 :=
      undirReachable_edge _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ e03⟩)
    obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hnoW hreach03).1
    unfold undirDistWithoutFY undirDistOn
    rw [← hqw]
    -- Any walk from 0 to 3 in `E_0 \ {e04}` either takes `e03` (weight 500000) or uses at least 2 fine edges (weight ≥ 1000)
    cases q with
    | @cons u1 v1 z1 a hs hd rest =>
      rcases a with ⟨⟨⟨e, heG⟩, heEr⟩, b⟩
      by_cases hlen0 : rest.length = 0
      · cases rest with
        | nil _ =>
          -- Single edge between 0 and 3 must be `e03` of weight 500000!
          fin_cases heG <;> cases b <;>
            simp only [undirArcSrc, undirArcDst] at hs hd <;>
            first
            | exact absurd hs (by decide)
            | exact absurd hd (by decide)
            | (simp [DirWalk.weight, baseQuarterlyEps]; norm_num)
        | cons _ _ _ _ => simp [DirWalk.length] at hlen0
      · cases rest with
        | nil _ => simp [DirWalk.length] at hlen0
        | cons a2 _ _ rest2 =>
          have h1 : 500 ≤ baseQuarterlyEps ⟨e, heG⟩ := by
            fin_cases heG <;> norm_num [baseQuarterlyEps]
          have h2 : 500 ≤ baseQuarterlyEps a2.1.1 := by
            rcases a2.1.1 with ⟨e2, he2⟩; fin_cases he2 <;> norm_num [baseQuarterlyEps]
          have h3 := undirWalk_weight_nonneg
            (fun x : (Finset.univ.erase baseQuarterlyGraph.eFY) => baseQuarterlyEps x.1)
            (fun x => heps_nn x.1) rest2
          simp only [DirWalk.weight]
          linarith
  have hfree_ge : 501000 ≤ optFree baseQuarterlyGraph baseQuarterlyEps (by omega) := by
    have h := (deg_last_one_bounds (by omega) baseQuarterlyGraph hconn baseQuarterlyEps heps_nn hdeg).2.2
    have hfy : baseQuarterlyEps baseQuarterlyGraph.eFY = 500000 := by
      simp [baseQuarterlyEps, SpanGraph.eFY]
    have h3 : (⟨4 - 1, by omega⟩ : Fin 5) = 3 := rfl
    rw [h3] at h
    linarith
  -- Upper bound: `optTree ≤ 501000` via spanning tree `T0 = {e02, e12, e23, e04}`!
  let T0 : Finset baseQuarterlyGraph.Edge := {e02, e12, e23, e04}
  have hT0_conn : UndirConnected (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2) T0 := by
    have h02 := undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e02 ∈ T0)
    have h12 := undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e12 ∈ T0)
    have h23 := undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e23 ∈ T0)
    have h04 := undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e04 ∈ T0)
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1)
        (fun e => e.1.2) T0 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact undirReachable_trans h02 (undirReachable_symm h12)
      · exact h02
      · exact undirReachable_trans h02 h23
      · exact h04
    intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
  have hT0_tree : IsFYSpanningTree baseQuarterlyGraph T0 :=
    ⟨by simp [T0, SpanGraph.eFY, e04], hT0_conn, by decide⟩
  have hT0_cost : treeCost baseQuarterlyGraph baseQuarterlyEps (by omega) T0 ≤ 501000 := by
    have hpath_le : ∀ (r : Fin 4) (P : Finset baseQuarterlyGraph.Edge),
        P ⊆ T0 →
        UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2) P
          r.castSucc r.succ →
        (∑ e ∈ treePathEdges baseQuarterlyGraph T0 r.castSucc r.succ, baseQuarterlyEps e) ≤
          ∑ e ∈ P, baseQuarterlyEps e := by
      intro r P hPT hP
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he; classical
        have hnot := (Finset.mem_filter.mp he).2
        by_contra heP
        exact hnot (undirReachable_mono
          (fun x hx => Finset.mem_erase.mpr ⟨fun hxe => heP (by subst hxe; exact hx), hPT hx⟩) hP)
      · intro e _ _; exact heps_nn e
    refine Finset.sup'_le _ _ fun r _ => ?_
    fin_cases r
    · have hP : UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e02, e12} 0 1 :=
        undirReachable_trans
          (undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
            (Finset.mem_insert_self e02 {e12}))
          (undirReachable_symm (undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1)
            (fun e => e.1.2) (Finset.mem_insert_of_mem (Finset.mem_singleton_self e12))))
      calc _ ≤ ∑ e ∈ ({e02, e12} : Finset baseQuarterlyGraph.Edge), baseQuarterlyEps e :=
            hpath_le 0 {e02, e12} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 1000 := by simp [baseQuarterlyEps, e02, e12]; norm_num
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e12} 1 2 :=
        undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          (Finset.mem_singleton_self e12)
      calc _ ≤ ∑ e ∈ ({e12} : Finset baseQuarterlyGraph.Edge), baseQuarterlyEps e :=
            hpath_le 1 {e12} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 500 := by simp [baseQuarterlyEps, e12]
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e23} 2 3 :=
        undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          (Finset.mem_singleton_self e23)
      calc _ ≤ ∑ e ∈ ({e23} : Finset baseQuarterlyGraph.Edge), baseQuarterlyEps e :=
            hpath_le 2 {e23} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 500 := by simp [baseQuarterlyEps, e23]
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e23, e02, e04} 3 4 :=
        undirReachable_trans
          (undirReachable_symm (undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1)
            (fun e => e.1.2) (Finset.mem_insert_self e23 {e02, e04})))
          (undirReachable_trans
            (undirReachable_symm (undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1)
              (fun e => e.1.2) (Finset.mem_insert_of_mem (Finset.mem_insert_self e02 {e04}))))
            (undirReachable_edge (fun e : baseQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self e04)))))
      calc _ ≤ ∑ e ∈ ({e23, e02, e04} : Finset baseQuarterlyGraph.Edge), baseQuarterlyEps e :=
            hpath_le 3 {e23, e02, e04} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 501000 := by simp [baseQuarterlyEps, e23, e02, e04]; norm_num
  have htree_le : optTree baseQuarterlyGraph baseQuarterlyEps (by omega) ≤ 501000 := by
    unfold optTree
    have hbdd : BddBelow {c : ℝ | ∃ T, IsFYSpanningTree baseQuarterlyGraph T ∧
        treeCost baseQuarterlyGraph baseQuarterlyEps (by omega) T = c} :=
      ⟨0, fun c ⟨S, _, hc⟩ => hc ▸ le_trans (Finset.sum_nonneg fun e _ => heps_nn e)
        (Finset.le_sup' (fun r : Fin 4 => ∑ e ∈ treePathEdges baseQuarterlyGraph S r.castSucc r.succ,
          baseQuarterlyEps e) (Finset.mem_univ 0))⟩
    exact (csInf_le hbdd ⟨T0, hT0_tree, rfl⟩).trans hT0_cost
  obtain ⟨_, hfree_frac, hfrac_int, hint_tree⟩ :=
    opt_chain_nonneg (by omega) baseQuarterlyGraph hconn baseQuarterlyEps heps_nn
  exact ⟨hconn, hdeg, hgreedy, by linarith, by linarith, by linarith, by linarith⟩

private lemma reliefQuarterly_sum_univ (f : reliefQuarterlyGraph.Edge → ℝ) :
    (∑ e : reliefQuarterlyGraph.Edge, f e) =
      f ⟨(0, 1), by decide⟩ + f ⟨(1, 2), by decide⟩ + f ⟨(2, 3), by decide⟩ +
      f ⟨(0, 2), by decide⟩ + f ⟨(0, 3), by decide⟩ + f ⟨(0, 4), by decide⟩ +
      f ⟨(2, 4), by decide⟩ := by
  let e01 : reliefQuarterlyGraph.Edge := ⟨(0, 1), by decide⟩
  let e12 : reliefQuarterlyGraph.Edge := ⟨(1, 2), by decide⟩
  let e23 : reliefQuarterlyGraph.Edge := ⟨(2, 3), by decide⟩
  let e02 : reliefQuarterlyGraph.Edge := ⟨(0, 2), by decide⟩
  let e03 : reliefQuarterlyGraph.Edge := ⟨(0, 3), by decide⟩
  let e04 : reliefQuarterlyGraph.Edge := ⟨(0, 4), by decide⟩
  let e24 : reliefQuarterlyGraph.Edge := ⟨(2, 4), by decide⟩
  have hU : (Finset.univ : Finset reliefQuarterlyGraph.Edge) =
      {e01, e12, e23, e02, e03, e04, e24} := by
    ext ⟨p, hp⟩
    fin_cases hp <;> simp [e01, e12, e23, e02, e03, e04, e24]
  rw [hU]
  have hne : ∀ a b : reliefQuarterlyGraph.Edge, a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h hab => h (congrArg Subtype.val hab)
  have h1 : e01 ∉ ({e12, e23, e02, e03, e04, e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
      hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩
  have h2 : e12 ∉ ({e23, e02, e03, e04, e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
      hne _ _ (by decide), hne _ _ (by decide)⟩
  have h3 : e23 ∉ ({e02, e03, e04, e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩
  have h4 : e02 ∉ ({e03, e04, e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩
  have h5 : e03 ∉ ({e04, e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by decide), hne _ _ (by decide)⟩
  have h6 : e04 ∉ ({e24} : Finset reliefQuarterlyGraph.Edge) := by
    simp only [Finset.mem_singleton]; exact hne _ _ (by decide)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_singleton]
  ring

private lemma reliefQuarterly_free_int_tree :
    reliefQuarterlyGraph.IsConnected ∧
    reliefQuarterlyGraph.IsConnectedWithoutFY ∧
    optFree reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 1000 ∧
    optInt reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 501000 ∧
    optTree reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 501000 := by
  let e01 : reliefQuarterlyGraph.Edge := ⟨(0, 1), by decide⟩
  let e12 : reliefQuarterlyGraph.Edge := ⟨(1, 2), by decide⟩
  let e23 : reliefQuarterlyGraph.Edge := ⟨(2, 3), by decide⟩
  let e02 : reliefQuarterlyGraph.Edge := ⟨(0, 2), by decide⟩
  let e03 : reliefQuarterlyGraph.Edge := ⟨(0, 3), by decide⟩
  let e04 : reliefQuarterlyGraph.Edge := ⟨(0, 4), by decide⟩
  let e24 : reliefQuarterlyGraph.Edge := ⟨(2, 4), by decide⟩
  have hFY : reliefQuarterlyGraph.eFY = e04 := rfl
  have heps_pos : ∀ e : reliefQuarterlyGraph.Edge, 0 < reliefQuarterlyEps e := by
    intro ⟨p, hp⟩; fin_cases hp <;> norm_num [reliefQuarterlyEps]
  have heps_nn : ∀ e : reliefQuarterlyGraph.Edge, 0 ≤ reliefQuarterlyEps e :=
    fun e => le_of_lt (heps_pos e)
  -- Connectivity without `eFY` (and hence with `eFY`)
  have hconnW : reliefQuarterlyGraph.IsConnectedWithoutFY := by
    have h01 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (Finset.mem_erase.mpr ⟨(by intro h; have := congrArg Subtype.val h; revert this; decide :
        e01 ≠ reliefQuarterlyGraph.eFY), Finset.mem_univ e01⟩)
    have h12 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (Finset.mem_erase.mpr ⟨(by intro h; have := congrArg Subtype.val h; revert this; decide :
        e12 ≠ reliefQuarterlyGraph.eFY), Finset.mem_univ e12⟩)
    have h23 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (Finset.mem_erase.mpr ⟨(by intro h; have := congrArg Subtype.val h; revert this; decide :
        e23 ≠ reliefQuarterlyGraph.eFY), Finset.mem_univ e23⟩)
    have h24 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (Finset.mem_erase.mpr ⟨(by intro h; have := congrArg Subtype.val h; revert this; decide :
        e24 ≠ reliefQuarterlyGraph.eFY), Finset.mem_univ e24⟩)
    have h0v : ∀ v : Fin 5, reliefQuarterlyGraph.ReachableWithoutFY 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact h01
      · exact undirReachable_trans h01 h12
      · exact undirReachable_trans (undirReachable_trans h01 h12) h23
      · exact undirReachable_trans (undirReachable_trans h01 h12) h24
    intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
  have hconn : reliefQuarterlyGraph.IsConnected :=
    fun u v => undirReachable_mono (Finset.erase_subset _ _) (hconnW u v)
  -- `optFree = 1000`
  have hoptFree : optFree reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 1000 := by
    rw [optFree_eq_sup_undirDist (by omega) reliefQuarterlyGraph hconn reliefQuarterlyEps heps_nn]
    have hno := undir_noNegCycle (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      reliefQuarterlyEps heps_nn Finset.univ
    have hle : ∀ r : Fin 4, undirDist reliefQuarterlyGraph reliefQuarterlyEps r.castSucc r.succ ≤ 1000 := by
      intro r; unfold undirDist undirDistOn; fin_cases r
      · let p : DirWalk (undirArcSrc (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2)) 0 1 := .cons (⟨e01, Finset.mem_univ _⟩, true) rfl rfl (.nil 1)
        exact (dirDist_le_weight _ _ _ hno p).trans (by simp [p, DirWalk.weight, reliefQuarterlyEps, e01]; norm_num)
      · let p : DirWalk (undirArcSrc (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2)) 1 2 := .cons (⟨e12, Finset.mem_univ _⟩, true) rfl rfl (.nil 2)
        exact (dirDist_le_weight _ _ _ hno p).trans (by simp [p, DirWalk.weight, reliefQuarterlyEps, e12]; norm_num)
      · let p : DirWalk (undirArcSrc (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2)) 2 3 := .cons (⟨e23, Finset.mem_univ _⟩, true) rfl rfl (.nil 3)
        exact (dirDist_le_weight _ _ _ hno p).trans (by simp [p, DirWalk.weight, reliefQuarterlyEps, e23]; norm_num)
      · let p : DirWalk (undirArcSrc (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => e.1.1.1)
            (fun e => e.1.1.2)) 3 4 :=
          .cons (⟨e23, Finset.mem_univ _⟩, false) rfl rfl
            (.cons (⟨e24, Finset.mem_univ _⟩, true) rfl rfl (.nil 4))
        exact (dirDist_le_weight _ _ _ hno p).trans
          (by simp [p, DirWalk.weight, reliefQuarterlyEps, e23, e24]; norm_num)
    have hge : 1000 ≤ undirDist reliefQuarterlyGraph reliefQuarterlyEps 3 4 := by
      have : Fintype (Finset.univ : Finset reliefQuarterlyGraph.Edge) := Finset.fintypeCoeSort _
      obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno (hconn 3 4)).1
      unfold undirDist undirDistOn
      rw [← hqw]
      -- Since `(3, 4) ∉ E`, every walk from `3` to `4` has at least 2 edges, each of weight `≥ 500`!
      cases q with
      | @cons u1 v1 z1 a1 hs1 hd1 rest1 =>
        cases rest1 with
        | nil _ =>
          rcases a1 with ⟨⟨⟨e, heG⟩, _⟩, b⟩
          fin_cases heG <;> cases b <;> simp only [undirArcSrc, undirArcDst] at hs1 hd1 <;>
            first | exact absurd hs1 (by decide) | exact absurd hd1 (by decide)
        | cons a2 _ _ rest2 =>
          have h1 : 500 ≤ reliefQuarterlyEps a1.1.1 := by
            rcases a1.1.1 with ⟨e1, he1⟩; fin_cases he1 <;> norm_num [reliefQuarterlyEps]
          have h2 : 500 ≤ reliefQuarterlyEps a2.1.1 := by
            rcases a2.1.1 with ⟨e2, he2⟩; fin_cases he2 <;> norm_num [reliefQuarterlyEps]
          have h3 := undirWalk_weight_nonneg
            (fun x : (Finset.univ : Finset reliefQuarterlyGraph.Edge) => reliefQuarterlyEps x.1)
            (fun x => heps_nn x.1) rest2
          simp only [DirWalk.weight]
          linarith
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun r _ => hle r
    · exact hge.trans (Finset.le_sup' (fun s : Fin 4 => undirDist reliefQuarterlyGraph reliefQuarterlyEps
        s.castSucc s.succ) (Finset.mem_univ 3))
  -- `optInt = optTree = 501000`
  let T0 : Finset reliefQuarterlyGraph.Edge := {e02, e12, e23, e04}
  have hT0_conn : UndirConnected (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2) T0 := by
    have h02 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e02 ∈ T0)
    have h12 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e12 ∈ T0)
    have h23 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e23 ∈ T0)
    have h04 := undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
      (by simp [T0] : e04 ∈ T0)
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1)
        (fun e => e.1.2) T0 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact undirReachable_trans h02 (undirReachable_symm h12)
      · exact h02
      · exact undirReachable_trans h02 h23
      · exact h04
    intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
  have hT0_tree : IsFYSpanningTree reliefQuarterlyGraph T0 :=
    ⟨by simp [T0, hFY], hT0_conn, by decide⟩
  have hT0_cost : treeCost reliefQuarterlyGraph reliefQuarterlyEps (by omega) T0 ≤ 501000 := by
    have hpath_le : ∀ (r : Fin 4) (P : Finset reliefQuarterlyGraph.Edge),
        P ⊆ T0 →
        UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2) P
          r.castSucc r.succ →
        (∑ e ∈ treePathEdges reliefQuarterlyGraph T0 r.castSucc r.succ, reliefQuarterlyEps e) ≤
          ∑ e ∈ P, reliefQuarterlyEps e := by
      intro r P hPT hP
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he; classical
        have hnot := (Finset.mem_filter.mp he).2
        by_contra heP
        exact hnot (undirReachable_mono
          (fun x hx => Finset.mem_erase.mpr ⟨fun hxe => heP (by subst hxe; exact hx), hPT hx⟩) hP)
      · intro e _ _; exact heps_nn e
    refine Finset.sup'_le _ _ fun r _ => ?_
    fin_cases r
    · have hP : UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e02, e12} 0 1 :=
        undirReachable_trans
          (undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
            (Finset.mem_insert_self e02 {e12}))
          (undirReachable_symm (undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1)
            (fun e => e.1.2) (Finset.mem_insert_of_mem (Finset.mem_singleton_self e12))))
      calc _ ≤ ∑ e ∈ ({e02, e12} : Finset reliefQuarterlyGraph.Edge), reliefQuarterlyEps e :=
            hpath_le 0 {e02, e12} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 1000 := by simp [reliefQuarterlyEps, e02, e12]; norm_num
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e12} 1 2 :=
        undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          (Finset.mem_singleton_self e12)
      calc _ ≤ ∑ e ∈ ({e12} : Finset reliefQuarterlyGraph.Edge), reliefQuarterlyEps e :=
            hpath_le 1 {e12} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 500 := by simp [reliefQuarterlyEps, e12]
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e23} 2 3 :=
        undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          (Finset.mem_singleton_self e23)
      calc _ ≤ ∑ e ∈ ({e23} : Finset reliefQuarterlyGraph.Edge), reliefQuarterlyEps e :=
            hpath_le 2 {e23} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 500 := by simp [reliefQuarterlyEps, e23]
        _ ≤ 501000 := by norm_num
    · have hP : UndirReachable (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
          {e23, e02, e04} 3 4 :=
        undirReachable_trans
          (undirReachable_symm (undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1)
            (fun e => e.1.2) (Finset.mem_insert_self e23 {e02, e04})))
          (undirReachable_trans
            (undirReachable_symm (undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1)
              (fun e => e.1.2) (Finset.mem_insert_of_mem (Finset.mem_insert_self e02 {e04}))))
            (undirReachable_edge (fun e : reliefQuarterlyGraph.Edge => e.1.1) (fun e => e.1.2)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self e04)))))
      calc _ ≤ ∑ e ∈ ({e23, e02, e04} : Finset reliefQuarterlyGraph.Edge), reliefQuarterlyEps e :=
            hpath_le 3 {e23, e02, e04} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
        _ = 501000 := by simp [reliefQuarterlyEps, e23, e02, e04]; norm_num
  have htree_le : optTree reliefQuarterlyGraph reliefQuarterlyEps (by omega) ≤ 501000 := by
    unfold optTree
    have hbdd : BddBelow {c : ℝ | ∃ T, IsFYSpanningTree reliefQuarterlyGraph T ∧
        treeCost reliefQuarterlyGraph reliefQuarterlyEps (by omega) T = c} :=
      ⟨0, fun c ⟨S, _, hc⟩ => hc ▸ le_trans (Finset.sum_nonneg fun e _ => heps_nn e)
        (Finset.le_sup' (fun r : Fin 4 => ∑ e ∈ treePathEdges reliefQuarterlyGraph S r.castSucc r.succ,
          reliefQuarterlyEps e) (Finset.mem_univ 0))⟩
    exact (csInf_le hbdd ⟨T0, hT0_tree, rfl⟩).trans hT0_cost
  have hint_ge : 501000 ≤ optInt reliefQuarterlyGraph reliefQuarterlyEps (by omega) := by
    have hlower : ∀ β : Fin 4 → reliefQuarterlyGraph.Edge → ℤ,
        IsFeasibleInt reliefQuarterlyGraph β →
        501000 ≤ maxRowErr (by omega) reliefQuarterlyEps (fun r e => (β r e : ℝ)) := by
      intro β hβ
      have hsum_fy : (∑ r : Fin 4, (β r e04 : ℝ)) = 1 := by
        simpa [hFY] using (isConservedLin_iff _ _).mp hβ.2 e04
      have hex_r0 : ∃ r0 : Fin 4, β r0 e04 ≠ 0 := by
        by_contra hall; push Not at hall
        have hzero : (∑ r : Fin 4, (β r e04 : ℝ)) = 0 := by simp [hall]
        linarith
      obtain ⟨r0, hr0_ne⟩ := hex_r0
      by_contra hlt
      push Not at hlt
      have hrow_lt : weightedL1 reliefQuarterlyEps (fun e => (β r0 e : ℝ)) < 501000 :=
        lt_of_le_of_lt (Finset.le_sup'
          (fun r : Fin 4 => weightedL1 reliefQuarterlyEps (fun e => (β r e : ℝ)))
          (Finset.mem_univ r0)) hlt
      have hsum7 : weightedL1 reliefQuarterlyEps (fun e => (β r0 e : ℝ)) =
          500 * |(β r0 e01 : ℝ)| + 500 * |(β r0 e12 : ℝ)| + 500 * |(β r0 e23 : ℝ)| +
          500 * |(β r0 e02 : ℝ)| + 500000 * |(β r0 e03 : ℝ)| +
          500000 * |(β r0 e04 : ℝ)| + 500 * |(β r0 e24 : ℝ)| := by
        unfold weightedL1
        rw [reliefQuarterly_sum_univ]
        simp [reliefQuarterlyEps, e01, e12, e23, e02, e03, e04, e24]
      rw [hsum7] at hrow_lt
      have hIntLt : 500 * |β r0 e01| + 500 * |β r0 e12| + 500 * |β r0 e23| +
          500 * |β r0 e02| + 500000 * |β r0 e03| + 500000 * |β r0 e04| +
          500 * |β r0 e24| < 501000 := by
        have : ((500 * |β r0 e01| + 500 * |β r0 e12| + 500 * |β r0 e23| +
            500 * |β r0 e02| + 500000 * |β r0 e03| + 500000 * |β r0 e04| +
            500 * |β r0 e24| : ℤ) : ℝ) < (501000 : ℤ) := by
          push_cast; exact hrow_lt
        exact_mod_cast this
      have hfl := (isUnbiased_iff_isUnitFlow reliefQuarterlyGraph r0 _).mp (hβ.1 r0)
      have hv0 := hfl 0; have hv1 := hfl 1; have hv2 := hfl 2; have hv3 := hfl 3; have hv4 := hfl 4
      rw [reliefQuarterly_sum_univ, reliefQuarterly_sum_univ] at hv0 hv1 hv2 hv3 hv4
      have hsmall : ∀ (a01 a12 a23 a02 a03 a04 a24 : ℤ),
          a04 ≠ 0 →
          500 * |a01| + 500 * |a12| + 500 * |a23| + 500 * |a02| +
            500000 * |a03| + 500000 * |a04| + 500 * |a24| < 501000 →
          a03 = 0 ∧ |a04| = 1 ∧ |a01| + |a12| + |a23| + |a02| + |a24| ≤ 1 := by
        intro a01 a12 a23 a02 a03 a04 a24 hne4 hlt4
        have h1 : 1 ≤ |a04| := Int.one_le_abs hne4
        have hnn1 : 0 ≤ |a01| := abs_nonneg _; have hnn2 : 0 ≤ |a12| := abs_nonneg _
        have hnn3 : 0 ≤ |a23| := abs_nonneg _; have hnn4 : 0 ≤ |a02| := abs_nonneg _
        have hnn5 : 0 ≤ |a03| := abs_nonneg _; have hnn7 : 0 ≤ |a24| := abs_nonneg _
        have ha03_lt : |a03| < 1 := by linarith
        have ha03_abs : |a03| = 0 := by omega
        have ha04_lt : |a04| < 2 := by linarith
        have ha04_abs : |a04| = 1 := by omega
        have hsum_lt : |a01| + |a12| + |a23| + |a02| + |a24| < 2 := by linarith
        have hsum_le : |a01| + |a12| + |a23| + |a02| + |a24| ≤ 1 := by omega
        exact ⟨abs_eq_zero.mp ha03_abs, ha04_abs, hsum_le⟩
      fin_cases r0
      · norm_num at hv0 hv1 hv2 hv3 hv4
        have hi1 : β 0 e12 - β 0 e01 = -1 := by exact_mod_cast hv1
        have hi4 : -β 0 e24 + -β 0 e04 = 0 := by exact_mod_cast hv4
        obtain ⟨_, ha04, hsum1⟩ := hsmall (β 0 e01) (β 0 e12) (β 0 e23) (β 0 e02)
          (β 0 e03) (β 0 e04) (β 0 e24) hr0_ne hIntLt
        have ha24 : |β 0 e24| = 1 := by
          have : β 0 e24 = -β 0 e04 := by linarith
          rw [this, abs_neg, ha04]
        have h01 : β 0 e01 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 0 e01), abs_nonneg (β 0 e12), abs_nonneg (β 0 e23), abs_nonneg (β 0 e02)])
        have h12 : β 0 e12 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 0 e01), abs_nonneg (β 0 e12), abs_nonneg (β 0 e23), abs_nonneg (β 0 e02)])
        linarith
      · norm_num at hv0 hv1 hv2 hv3 hv4
        have hi1 : β 1 e12 - β 1 e01 = 1 := by exact_mod_cast hv1
        have hi4 : -β 1 e24 + -β 1 e04 = 0 := by exact_mod_cast hv4
        obtain ⟨_, ha04, hsum1⟩ := hsmall (β 1 e01) (β 1 e12) (β 1 e23) (β 1 e02)
          (β 1 e03) (β 1 e04) (β 1 e24) hr0_ne hIntLt
        have ha24 : |β 1 e24| = 1 := by
          have : β 1 e24 = -β 1 e04 := by linarith
          rw [this, abs_neg, ha04]
        have h01 : β 1 e01 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 1 e01), abs_nonneg (β 1 e12), abs_nonneg (β 1 e23), abs_nonneg (β 1 e02)])
        have h12 : β 1 e12 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 1 e01), abs_nonneg (β 1 e12), abs_nonneg (β 1 e23), abs_nonneg (β 1 e02)])
        linarith
      · norm_num at hv0 hv1 hv2 hv3 hv4
        have hi3 : -β 2 e03 + -β 2 e23 = -1 := by exact_mod_cast hv3
        have hi4 : -β 2 e24 + -β 2 e04 = 0 := by exact_mod_cast hv4
        obtain ⟨ha03, ha04, hsum1⟩ := hsmall (β 2 e01) (β 2 e12) (β 2 e23) (β 2 e02)
          (β 2 e03) (β 2 e04) (β 2 e24) hr0_ne hIntLt
        have ha24 : |β 2 e24| = 1 := by
          have : β 2 e24 = -β 2 e04 := by linarith
          rw [this, abs_neg, ha04]
        have h23 : β 2 e23 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 2 e01), abs_nonneg (β 2 e12), abs_nonneg (β 2 e23), abs_nonneg (β 2 e02)])
        linarith
      · norm_num at hv0 hv1 hv2 hv3 hv4
        have hi2 : β 3 e23 + β 3 e24 - (β 3 e12 + β 3 e02) = 0 := by exact_mod_cast hv2
        have hi3 : -β 3 e03 + -β 3 e23 = 1 := by exact_mod_cast hv3
        obtain ⟨ha03, _, hsum1⟩ := hsmall (β 3 e01) (β 3 e12) (β 3 e23) (β 3 e02)
          (β 3 e03) (β 3 e04) (β 3 e24) hr0_ne hIntLt
        have h23 : β 3 e23 = -1 := by linarith
        have ha23 : |β 3 e23| = 1 := by rw [h23]; norm_num
        have h12 : β 3 e12 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 3 e01), abs_nonneg (β 3 e12), abs_nonneg (β 3 e02), abs_nonneg (β 3 e24)])
        have h02 : β 3 e02 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 3 e01), abs_nonneg (β 3 e12), abs_nonneg (β 3 e02), abs_nonneg (β 3 e24)])
        have h24 : β 3 e24 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (β 3 e01), abs_nonneg (β 3 e12), abs_nonneg (β 3 e02), abs_nonneg (β 3 e24)])
        linarith
    unfold optInt
    refine le_csInf ?_ (fun c ⟨β, hβ, hc⟩ => hc ▸ hlower β hβ)
    obtain ⟨hu, hc, _, hm⟩ := treeFlowEst_feasible (by omega) reliefQuarterlyGraph hT0_tree reliefQuarterlyEps
    exact ⟨treeCost reliefQuarterlyGraph reliefQuarterlyEps (by omega) T0,
      treeFlowEst reliefQuarterlyGraph T0,
      ⟨fun r => (isUnbiased_iff_isUnitFlow _ r _).mpr (hu r), (isConservedLin_iff _ _).mpr hc⟩, hm⟩
  obtain ⟨_, _, _, hint_tree⟩ :=
    opt_chain_nonneg (by omega) reliefQuarterlyGraph hconn reliefQuarterlyEps heps_nn
  exact ⟨hconn, hconnW, hoptFree, by linarith, by linarith⟩

private noncomputable def reliefZ (r : Fin 4) (e : reliefQuarterlyGraph.Edge) : ℝ :=
  let num : ℝ :=
    match r.val, e.1.1.val, e.1.2.val with
    | 0, 0, 1 => 1504502 | 0, 1, 2 => -502503 | 0, 0, 4 => 502503 | 0, 2, 4 => -502503
    | 1, 0, 1 => -502503 | 1, 1, 2 => 1504502 | 1, 0, 4 => 502503 | 1, 2, 4 => -502503
    | 2, 0, 1 => -501501 | 2, 1, 2 => -501501 | 2, 2, 3 => 2007005 | 2, 0, 4 => 501501 | 2, 2, 4 => -501501
    | 3, 0, 1 => -500498 | 3, 1, 2 => -500498 | 3, 2, 3 => -2007005 | 3, 0, 4 => 500498 | 3, 2, 4 => 1506507
    | _, _, _ => 0
  num / 2007005

private noncomputable def reliefHdual (e : reliefQuarterlyGraph.Edge) : ℝ :=
  match e.1.1.val, e.1.2.val with
  | 0, 2 => 50150 / 401
  | 0, 4 => 50200150 / 401
  | _, _ => 0

private noncomputable def reliefPdual (r k : Fin 4) : ℝ :=
  let num : ℝ :=
    match r.val, k.val with
    | 0, 0 => 50150 | 0, 1 => -50150 | 0, 2 => -50150 | 0, _ => 0
    | 1, 0 => -50150 | 1, 1 => 50150 | 1, 2 => -50150 | 1, _ => 0
    | 2, 0 => -50050 | 2, 1 => -50050 | 2, 2 => 50050 | 2, _ => -100100
    | _, 0 => -50150 | _, 1 => -50150 | _, 2 => -50150 | _, _ => 100300
  num / 401

private lemma reliefQuarterly_frac :
    optFrac reliefQuarterlyGraph reliefQuarterlyEps (by omega) = (50450800 : ℝ) / 401 := by
  let e04 : reliefQuarterlyGraph.Edge := ⟨(0, 4), by decide⟩
  have hFY : reliefQuarterlyGraph.eFY = e04 := rfl
  have hZ_feas : IsFeasibleFrac reliefQuarterlyGraph reliefZ := by
    constructor
    · intro r
      rw [isUnbiased_iff_isUnitFlow]
      intro w
      rw [reliefQuarterly_sum_univ, reliefQuarterly_sum_univ]
      fin_cases r <;> fin_cases w <;> (dsimp only [reliefZ]; norm_num)
    · rw [isConservedLin_iff]
      intro ⟨p, hp⟩
      fin_cases hp <;>
        (simp only [SpanGraph.eFY, Fin.sum_univ_four, Subtype.ext_iff]; dsimp only [reliefZ]; norm_num)
  have hZ_cost : maxRowErr (by omega) reliefQuarterlyEps reliefZ = (50450800 : ℝ) / 401 := by
    have hrow : ∀ r : Fin 4, weightedL1 reliefQuarterlyEps (reliefZ r) = (50450800 : ℝ) / 401 := by
      intro r
      unfold weightedL1
      rw [reliefQuarterly_sum_univ]
      fin_cases r <;> (dsimp only [reliefZ, reliefQuarterlyEps]; norm_num)
    unfold maxRowErr
    simp_rw [hrow]
    exact Finset.sup'_const _ _
  let lam : Fin 4 → ℝ := fun r =>
    match r.val with
    | 0 => 1003 / 4010
    | 1 => 1003 / 4010
    | 2 => 1001 / 4010
    | _ => 1003 / 4010
  have hlam_nn : ∀ r : Fin 4, 0 ≤ lam r := fun r => by fin_cases r <;> norm_num [lam]
  have hlam_sum : (∑ r : Fin 4, lam r) = 1 := by simp [lam, Fin.sum_univ_four]; norm_num
  have hspan_formula : ∀ (q : Fin 4 → ℝ),
      spanVal q (0, 1) = q 0 ∧
      spanVal q (1, 2) = q 1 ∧
      spanVal q (2, 3) = q 2 ∧
      spanVal q (0, 2) = q 0 + q 1 ∧
      spanVal q (0, 3) = q 0 + q 1 + q 2 ∧
      spanVal q (0, 4) = q 0 + q 1 + q 2 + q 3 ∧
      spanVal q (2, 4) = q 2 + q 3 := by
    intro q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [spanVal, cumPotential, Fin.sum_univ_four]; try ring)
  have hdual_feas : ∀ (r : Fin 4) (e : reliefQuarterlyGraph.Edge),
      |spanVal (reliefPdual r) e.1 + reliefHdual e| ≤ lam r * reliefQuarterlyEps e := by
    intro r ⟨p, hp⟩
    obtain ⟨hs01, hs12, hs23, hs02, hs03, hs04, hs24⟩ := hspan_formula (reliefPdual r)
    fin_cases hp
    · rw [hs01]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs12]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs23]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs02]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs03]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs04]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
    · rw [hs24]; fin_cases r <;> (dsimp only [reliefPdual, reliefHdual, lam, reliefQuarterlyEps]; norm_num)
  have hdual_obj : (∑ r : Fin 4, reliefPdual r r) + reliefHdual e04 = (50450800 : ℝ) / 401 := by
    simp only [Fin.sum_univ_four]; dsimp only [reliefPdual, reliefHdual, e04]; norm_num
  have hlower : ∀ α : Fin 4 → reliefQuarterlyGraph.Edge → ℝ,
      IsFeasibleFrac reliefQuarterlyGraph α →
      (50450800 : ℝ) / 401 ≤ maxRowErr (by omega) reliefQuarterlyEps α := by
    intro α hα
    have hunb_sum : (∑ r : Fin 4, ∑ e : reliefQuarterlyGraph.Edge,
        α r e * spanVal (reliefPdual r) e.1) = ∑ r : Fin 4, reliefPdual r r := by
      congr 1; ext r; exact hα.1 r (reliefPdual r)
    have hcons_sum : (∑ r : Fin 4, ∑ e : reliefQuarterlyGraph.Edge, α r e * reliefHdual e) =
        reliefHdual e04 := by
      simpa [linEst, hFY] using hα.2 reliefHdual
    have hcomb : (50450800 : ℝ) / 401 =
        ∑ r : Fin 4, ∑ e : reliefQuarterlyGraph.Edge, α r e * (spanVal (reliefPdual r) e.1 + reliefHdual e) := by
      rw [← hdual_obj, ← hunb_sum, ← hcons_sum, ← Finset.sum_add_distrib]
      congr 1; ext r; rw [← Finset.sum_add_distrib]
      congr 1; ext e; ring
    rw [hcomb]
    calc (∑ r : Fin 4, ∑ e : reliefQuarterlyGraph.Edge,
            α r e * (spanVal (reliefPdual r) e.1 + reliefHdual e))
        ≤ ∑ r : Fin 4, ∑ e : reliefQuarterlyGraph.Edge,
            |α r e| * (lam r * reliefQuarterlyEps e) := by
          apply Finset.sum_le_sum; intro r _
          apply Finset.sum_le_sum; intro e _
          calc α r e * (spanVal (reliefPdual r) e.1 + reliefHdual e)
              ≤ |α r e * (spanVal (reliefPdual r) e.1 + reliefHdual e)| := le_abs_self _
            _ = |α r e| * |spanVal (reliefPdual r) e.1 + reliefHdual e| := abs_mul _ _
            _ ≤ |α r e| * (lam r * reliefQuarterlyEps e) :=
                mul_le_mul_of_nonneg_left (hdual_feas r e) (abs_nonneg _)
      _ = ∑ r : Fin 4, lam r * weightedL1 reliefQuarterlyEps (α r) := by
          congr 1; ext r; unfold weightedL1; rw [Finset.mul_sum]; congr 1; ext e; ring
      _ ≤ ∑ r : Fin 4, lam r * maxRowErr (by omega) reliefQuarterlyEps α := by
          apply Finset.sum_le_sum; intro r _
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun s : Fin 4 => weightedL1 reliefQuarterlyEps (α s)) (Finset.mem_univ r))
            (hlam_nn r)
      _ = maxRowErr (by omega) reliefQuarterlyEps α := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
  unfold optFrac
  apply le_antisymm
  · exact csInf_le ⟨(50450800 : ℝ) / 401, fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα⟩
      ⟨reliefZ, hZ_feas, hZ_cost⟩
  · exact le_csInf ⟨(50450800 : ℝ) / 401, reliefZ, hZ_feas, hZ_cost⟩
      (fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα)

private lemma reliefQuarterly_props :
    reliefQuarterlyGraph.IsConnected ∧
    reliefQuarterlyGraph.IsConnectedWithoutFY ∧
    optFree reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 1000 ∧
    optInt reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 501000 ∧
    optTree reliefQuarterlyGraph reliefQuarterlyEps (by omega) = 501000 ∧
    optFrac reliefQuarterlyGraph reliefQuarterlyEps (by omega) = (50450800 : ℝ) / 401 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reliefQuarterly_free_int_tree
  exact ⟨h1, h2, h3, h4, h5, reliefQuarterly_frac⟩

/-! ### 3. Proof of Compared Theorem 7 -/

/-- Theorem 7 (Cut-Edge Collapse Criterion & Exact Semiannual-Relief Certificate). -/
theorem cut_edge_collapse_and_semiannual_relief
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e) :
    ((¬ G.IsConnectedWithoutFY →
        G.ReachableWithoutFY 0 0 ∧ ¬ G.ReachableWithoutFY 0 (Fin.last n) ∧
        (∀ (r : Fin n) (α : G.Edge → ℝ), IsUnbiased G r α →
          (G.ReachableWithoutFY 0 r.castSucc ∧ ¬ G.ReachableWithoutFY 0 r.succ → α G.eFY = 1) ∧
          (¬ G.ReachableWithoutFY 0 r.castSucc ∧ G.ReachableWithoutFY 0 r.succ → α G.eFY = -1) ∧
          ((G.ReachableWithoutFY 0 r.castSucc ↔ G.ReachableWithoutFY 0 r.succ) → α G.eFY = 0)) ∧
        (∃ r : Fin n, ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 1) ∧
        ε G.eFY ≤ optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        ((∀ e : G.Edge, 0 < ε e) →
          ε G.eFY < optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
      ((∀ e : G.Edge, e.1.2 = Fin.last n → e = G.eFY) →
        (∀ α : G.Edge → ℝ,
          IsUnbiased G ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ α →
            α G.eFY = 1) ∧
        (∀ r : Fin n, r.val + 1 < n → ∀ α : G.Edge → ℝ, IsUnbiased G r α → α G.eFY = 0) ∧
        ε G.eFY + undirDistWithoutFY G ε 0
            ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩ ≤
          optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))) ∧
    (baseQuarterlyGraph.IsConnected ∧
      (∀ e : baseQuarterlyGraph.Edge, e.1.2 = Fin.last 4 → e = baseQuarterlyGraph.eFY) ∧
      greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, Nat.lt_succ_self 3⟩ = some 1000000 ∧
      optFree baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optFrac baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optInt baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optTree baseQuarterlyGraph baseQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      reliefQuarterlyGraph.IsConnected ∧
      reliefQuarterlyGraph.IsConnectedWithoutFY ∧
      optFree reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 1000 ∧
      optInt reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optTree reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) = 501000 ∧
      optFrac reliefQuarterlyGraph reliefQuarterlyEps (Nat.zero_lt_succ 3) =
        (50450800 : ℝ) / 401) := by
  have hεnn : ∀ e, 0 ≤ ε e := hε
  obtain ⟨_, hfree_frac, _, _⟩ := opt_chain_nonneg hn G hconn ε hεnn
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := baseQuarterly_props
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := reliefQuarterly_props
  refine ⟨⟨fun hbridge => ?_, fun hdeg => ?_⟩,
    ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hr1, hr2, hr3, hr4, hr5, hr6⟩⟩
  · obtain ⟨h00, h0n, hcut⟩ := bridge_cut_identity hn G hconn hbridge
    obtain ⟨r0, hr0_in, hr0_out⟩ := bridge_exists_crossing_period hn G h0n
    have hforce : ∀ α : G.Edge → ℝ, IsUnbiased G r0 α → α G.eFY = 1 :=
      fun α hunb => (hcut r0 α hunb).1 ⟨hr0_in, hr0_out⟩
    have hle_free : ε G.eFY ≤ optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) := by
      obtain ⟨⟨α0, hunb0, hα0_eq⟩, _⟩ := exists_unbiased_shortest_path G hconn ε hεnn r0
      have h1 : ε G.eFY ≤ weightedL1 ε α0 := by
        have hs := Finset.single_le_sum (f := fun e : G.Edge => ε e * |α0 e|)
          (fun e _ => mul_nonneg (hεnn e) (abs_nonneg _)) (Finset.mem_univ G.eFY)
        rw [hforce α0 hunb0, abs_one, mul_one] at hs
        exact hs
      rw [optFree_eq_sup_undirDist (by omega) G hconn ε hεnn]
      exact (h1.trans_eq hα0_eq).trans
        (Finset.le_sup' (fun s : Fin n => undirDist G ε s.castSucc s.succ) (Finset.mem_univ r0))
    exact ⟨h00, h0n, hcut, ⟨r0, hforce⟩, hle_free,
      fun hεpos => (bridge_optFree_gt hn G hconn ε hεpos hbridge).2, hfree_frac⟩
  · obtain ⟨ha, hb, hc⟩ := deg_last_one_bounds hn G hconn ε hεnn hdeg
    exact ⟨ha, hb, hc, hfree_frac⟩

end IntervalFlowRoundingGap
