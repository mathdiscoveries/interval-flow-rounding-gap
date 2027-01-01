/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.FlowOpt

/-!
# Contracted-MST Constructive Upper Bound and 5-Edge Separation (`IntervalFlowRoundingGap.ContractedMst`)

Proves Compared Theorem 4 (Main Theorem A), for connected `G` with `n ≥ 2` and `ε ≥ 0`:
- `contracted_mst_upper_bound_and_separation`: lifting any MST `T'` of `G' = G / {0, n}` to
  `T = T' ∪ {eFY} ∈ T_FY(G)` satisfies `w(T') ≤ ∑ d_r - δ_max ≤ ((n - 1)/n) ∑ d_r`, yielding the
  per-estimator bound, optimum-to-optimum bound `OPT_int ≤ OPT_tree ≤ ε_{eFY} + w(T') ≤ n OPT_frac - δ_max`,
  strict integrality gap `< n` under `ε > 0`, and the exact 5-edge separation `OPT_int = 6 < 7 = OPT_tree`.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Lifting a Contracted Spanning Tree `T'` to `T = T' ∪ {eFY}` -/

lemma liftContractedTree_isFYSpanningTree {n : ℕ} (hn : 1 ≤ n) (G : SpanGraph n)
    {T' : Finset G.NonFYEdge} (hT' : IsContractedSpanningTree G (by omega) T') :
    IsFYSpanningTree G (liftContractedTree G T') := by
  set T := liftContractedTree G T'
  have hFY_mem : G.eFY ∈ T := Finset.mem_insert_self _ _
  have hFY_not_map : G.eFY ∉ T'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨e, _, he⟩
    exact e.2 he
  have hcard : T.card = n := by
    dsimp [T, liftContractedTree]
    rw [Finset.card_insert_of_notMem hFY_not_map, Finset.card_map]
    have := hT'.2
    omega
  -- Step 1: every `v : Fin (n + 1)` reaches `(contractMap _ v).castSucc` in `T`
  have hproj_reach : ∀ v : Fin (n + 1),
      UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T
        v (contractMap (by omega) v).castSucc := by
    intro v
    unfold contractMap
    by_cases hlt : v.val < n
    · have heq : (⟨v.val, hlt⟩ : Fin n).castSucc = v := by ext; rfl
      simp only [hlt, ↓reduceDIte, heq]
      exact undirReachable_refl _ _ _ v
    · have hvlast : v = Fin.last n := by ext; simp; omega
      have h0 : (⟨0, by omega⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := by ext; rfl
      have hlt' : ¬ (Fin.last n).val < n := by simp
      rw [hvlast]
      simp only [hlt', ↓reduceDIte, h0]
      exact undirReachable_symm (undirReachable_edge (fun e : G.Edge => e.1.1)
        (fun e : G.Edge => e.1.2) hFY_mem)
  -- Step 2: reachability in `T'` lifts to reachability of `.castSucc` vertices in `T`
  have hlift_reach : ∀ u' v' : Fin n,
      UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) T' u' v' →
      UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T
        u'.castSucc v'.castSucc := by
    intro u' v' ⟨p⟩
    induction p with
    | nil x => exact undirReachable_refl _ _ _ _
    | @cons x y z a hs hd rest ih =>
      rcases a with ⟨⟨e', he'T'⟩, b⟩
      have heT : e'.1 ∈ T := Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨e', he'T', rfl⟩)
      have hedge : UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T
          e'.1.1.1 e'.1.1.2 := undirReachable_edge _ _ heT
      have hstep : UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) T
          x.castSucc y.castSucc := by
        cases b <;> simp only [undirArcSrc, undirArcDst, contractedSrc, contractedDst] at hs hd
        · rw [← hs, ← hd]
          exact undirReachable_trans (undirReachable_symm (hproj_reach e'.1.1.2))
            (undirReachable_trans (undirReachable_symm hedge) (hproj_reach e'.1.1.1))
        · rw [← hs, ← hd]
          exact undirReachable_trans (undirReachable_symm (hproj_reach e'.1.1.1))
            (undirReachable_trans hedge (hproj_reach e'.1.1.2))
      exact undirReachable_trans hstep ih
  refine ⟨hFY_mem, fun u v => ?_, hcard⟩
  exact undirReachable_trans (hproj_reach u)
    (undirReachable_trans (hlift_reach _ _ (hT'.1 _ _)) (undirReachable_symm (hproj_reach v)))

lemma liftContractedTree_sum_eq {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ)
    (T' : Finset G.NonFYEdge) :
    (∑ e ∈ liftContractedTree G T', ε e) = ε G.eFY + ∑ e ∈ T', ε e.1 := by
  unfold liftContractedTree
  have hFY_not_map : G.eFY ∉ T'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨e, _, he⟩
    exact e.2 he
  rw [Finset.sum_insert hFY_not_map, Finset.sum_map]
  rfl

lemma treeCost_le_sum_tree {n : ℕ} (hn : 1 ≤ n) (G : SpanGraph n) (ε : G.Edge → ℝ)
    (hε : ∀ e, 0 ≤ ε e) (T : Finset G.Edge) :
    treeCost G ε (by omega) T ≤ ∑ e ∈ T, ε e := by
  unfold treeCost
  refine Finset.sup'_le _ _ fun r _ => ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he; classical exact (Finset.mem_filter.mp he).1
  · intro e _ _; exact hε e

/-! ### 2. Contracted-MST Weight Bound with `δ_max` Slack -/

private lemma walk_edgeFinset_props {V E : Type} [DecidableEq E] {src dst : E → V}
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {S : Finset E} {u v : V}
    (p : DirWalk
      (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
      (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1)) u v) :
    let F : Finset E := (p.arcs.map fun a => a.1.1).toFinset
    UndirReachable src dst F u v ∧ (∑ e ∈ F, w e) ≤ p.weight (fun a => w a.1.1) := by
  induction p with
  | nil x =>
    exact ⟨undirReachable_refl _ _ _ x, by simp [DirWalk.arcs, DirWalk.weight]⟩
  | @cons x y z a hs hd rest ih =>
    rcases a with ⟨⟨e, heS⟩, b⟩
    dsimp only at ih ⊢
    set Frest : Finset E := (rest.arcs.map fun c => c.1.1).toFinset
    have hFeq : ((DirWalk.cons (⟨e, heS⟩, b) hs hd rest).arcs.map fun c => c.1.1).toFinset =
        insert e Frest := by
      simp [DirWalk.arcs, Frest]
    rw [hFeq]
    have hreach_step : UndirReachable src dst (insert e Frest) x y := by
      have he : e ∈ insert e Frest := Finset.mem_insert_self e Frest
      cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
      · rw [← hs, ← hd]; exact undirReachable_symm (undirReachable_edge src dst he)
      · rw [← hs, ← hd]; exact undirReachable_edge src dst he
    have hreach : UndirReachable src dst (insert e Frest) x z :=
      undirReachable_trans hreach_step (undirReachable_mono (Finset.subset_insert e Frest) ih.1)
    have hsum : (∑ t ∈ insert e Frest, w t) ≤
        (DirWalk.cons (⟨e, heS⟩, b) hs hd rest).weight (fun c => w c.1.1) := by
      change (∑ t ∈ insert e Frest, w t) ≤ w e + rest.weight (fun c => w c.1.1)
      by_cases hem : e ∈ Frest
      · rw [Finset.insert_eq_of_mem hem]
        linarith [hw e, ih.2]
      · rw [Finset.sum_insert hem]
        linarith [ih.2]
    exact ⟨hreach, hsum⟩

lemma contracted_mst_weight_le_sum_sub_deltaMax {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n)
    (hconn : G.IsConnected) (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e)
    (T' : Finset G.NonFYEdge) (hMST : IsContractedMST G ε (by omega) T') :
    (∑ e ∈ T', ε e.1) ≤
      (∑ r : Fin n, contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) -
      deltaMax G ε (by omega) := by
  set d : Fin n → ℝ := fun r =>
    contractedDist G ε (by omega) (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨rStar, _, hrStar_eq⟩ := Finset.exists_mem_eq_sup' hne d
  have hdelta_eq : deltaMax G ε (by omega) = d rStar := hrStar_eq
  -- For each `r : Fin n`, extract an edge set `E_r` connecting `π(r - 1)` to `π(r)` with weight `≤ d r`
  have hex_E : ∀ r : Fin n, ∃ E_r : Finset G.NonFYEdge,
      UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) E_r
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) ∧
      (∑ e ∈ E_r, ε e.1) ≤ d r := by
    intro r
    have : Fintype (Finset.univ : Finset G.NonFYEdge) := Finset.fintypeCoeSort Finset.univ
    have hno := undir_noNegCycle (contractedSrc G (by omega)) (contractedDst G (by omega))
      (fun e : G.NonFYEdge => ε e.1) (fun e => hε e.1) Finset.univ
    obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno
      (contracted_connected (by omega) G hconn
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ))).1
    obtain ⟨hr, hsum⟩ := walk_edgeFinset_props (fun e : G.NonFYEdge => ε e.1) (fun e => hε e.1) q
    refine ⟨_, hr, ?_⟩
    rw [hqw] at hsum
    exact hsum
  choose E_w hE_reach hE_sum using hex_E
  -- Form the edge union `H` omitting `rStar`
  set H : Finset G.NonFYEdge := (Finset.univ.erase rStar).biUnion E_w
  -- Prove `H` is connected on `Fin n` by traversing the cyclic chain starting at `(rStar + 1) mod n`
  have hlink_H : ∀ r : Fin n, r ≠ rStar →
      UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) H
        r ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro r hrne
    have hsub : E_w r ⊆ H := Finset.subset_biUnion_of_mem E_w (Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ r⟩)
    have h1 : contractMap (by omega) r.castSucc = r := by
      ext; unfold contractMap; simp [r.isLt]
    have h2 : contractMap (by omega) r.succ = ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; unfold contractMap
      by_cases hlt : r.val + 1 < n
      · simp only [Fin.val_succ, hlt, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
      · have heq : r.val + 1 = n := by omega
        simp only [Fin.val_succ, heq, lt_self_iff_false, ↓reduceDIte, Nat.mod_self]
    have hreach := undirReachable_mono hsub (hE_reach r)
    rwa [h1, h2] at hreach
  have hchain : ∀ k : ℕ, k < n →
      UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) H
        ⟨(rStar.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(rStar.val + 1 + k) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero => intro _; exact undirReachable_refl _ _ _ _
    | succ k ih =>
      intro hk
      let cur : Fin n := ⟨(rStar.val + 1 + k) % n, Nat.mod_lt _ (by omega)⟩
      have hcur_ne : cur ≠ rStar := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [cur] at hval
        -- `(rStar.val + 1 + k) % n = rStar.val` is impossible for `0 ≤ k < n - 1`
        have hklt : 1 + k < n := by omega
        have hlt_r : rStar.val < n := rStar.isLt
        by_cases hsum : rStar.val + 1 + k < n
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · have hsub : rStar.val + 1 + k - n < n := by omega
          have hmod : (rStar.val + 1 + k) % n = rStar.val + 1 + k - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          rw [hmod] at hval; omega
      have hstep := hlink_H cur hcur_ne
      have hnext : (⟨(cur.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(rStar.val + 1 + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [cur]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hnext] at hstep
      exact undirReachable_trans (ih (by omega)) hstep
  have hH_conn : UndirConnected (contractedSrc G (by omega)) (contractedDst G (by omega)) H := by
    have hbase : ∀ v : Fin n,
        UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) H
          ⟨(rStar.val + 1) % n, Nat.mod_lt _ (by omega)⟩ v := by
      intro v
      set k := (v.val + n - (rStar.val + 1) % n) % n
      have hk : k < n := Nat.mod_lt _ (by omega)
      have hreach := hchain k hk
      have hveq : (⟨(rStar.val + 1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
        ext
        dsimp [k]
        have h1 : (rStar.val + 1) % n < n := Nat.mod_lt _ (by omega)
        have hv : v.val < n := v.isLt
        have hmod1 : (rStar.val + 1 + (v.val + n - (rStar.val + 1) % n) % n) % n =
            ((rStar.val + 1) % n + (v.val + n - (rStar.val + 1) % n)) % n := by
          rw [Nat.add_mod (rStar.val + 1), Nat.mod_mod]
          conv_rhs => rw [Nat.add_mod]
          rw [Nat.mod_mod]
        rw [hmod1]
        have hadd : (rStar.val + 1) % n + (v.val + n - (rStar.val + 1) % n) = v.val + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rwa [hveq] at hreach
    intro u v
    exact undirReachable_trans (undirReachable_symm (hbase u)) (hbase v)
  -- Extract a spanning tree `T_H ⊆ H` of `G'`
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfor0 : numComps (contractedSrc G (by omega)) (contractedDst G (by omega)) ∅ +
      (∅ : Finset G.NonFYEdge).card = Fintype.card (Fin n) := by
    simp [numComps_empty]
  obtain ⟨T_H, _, hTH_sub, hTH_conn, hTH_card⟩ := exists_spanningTree_between
    (contractedSrc G (by omega)) (contractedDst G (by omega)) (Finset.empty_subset H) hfor0 hH_conn
  rw [Fintype.card_fin] at hTH_card
  have hTH_tree : IsContractedSpanningTree G (by omega) T_H := ⟨hTH_conn, hTH_card⟩
  -- Chain inequalities: `w(T') ≤ w(T_H) ≤ w(H) ≤ ∑_{r ≠ rStar} w(E_r) ≤ ∑_{r ≠ rStar} d r`
  have hbiUnion_le : (∑ e ∈ H, ε e.1) ≤ ∑ r ∈ Finset.univ.erase rStar, ∑ e ∈ E_w r, ε e.1 := by
    have hgen : ∀ S : Finset (Fin n),
        (∑ e ∈ S.biUnion E_w, ε e.1) ≤ ∑ r ∈ S, ∑ e ∈ E_w r, ε e.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : (∑ e ∈ E_w a ∪ S'.biUnion E_w, ε e.1) ≤
            (∑ e ∈ E_w a, ε e.1) + ∑ e ∈ S'.biUnion E_w, ε e.1 := by
          have h := Finset.sum_union_inter (s₁ := E_w a) (s₂ := S'.biUnion E_w) (f := fun e : G.NonFYEdge => ε e.1)
          have hnn : 0 ≤ ∑ e ∈ E_w a ∩ S'.biUnion E_w, ε e.1 := Finset.sum_nonneg fun e _ => hε e.1
          linarith
        linarith
    exact hgen (Finset.univ.erase rStar)
  calc (∑ e ∈ T', ε e.1)
      ≤ ∑ e ∈ T_H, ε e.1 := hMST.2 T_H hTH_tree
    _ ≤ ∑ e ∈ H, ε e.1 := Finset.sum_le_sum_of_subset_of_nonneg hTH_sub (fun e _ _ => hε e.1)
    _ ≤ ∑ r ∈ Finset.univ.erase rStar, ∑ e ∈ E_w r, ε e.1 := hbiUnion_le
    _ ≤ ∑ r ∈ Finset.univ.erase rStar, d r := Finset.sum_le_sum fun r _ => hE_sum r
    _ = (∑ r : Fin n, d r) - d rStar := Finset.sum_erase_eq_sub (Finset.mem_univ rStar)
    _ = (∑ r : Fin n, d r) - deltaMax G ε (by omega) := by rw [hdelta_eq]

/-! ### 3. 5-Edge Unicyclic Separation Witness (`OPT_int = 6 < 7 = OPT_tree`) -/

private lemma unicyclicFiveEdge_separation :
    unicyclicFiveEdgeGraph.IsConnected ∧
    optInt unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) = 6 ∧
    optTree unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) = 7 := by
  let e02 : unicyclicFiveEdgeGraph.Edge := ⟨(0, 2), by decide⟩
  let e03 : unicyclicFiveEdgeGraph.Edge := ⟨(0, 3), by decide⟩
  let e04 : unicyclicFiveEdgeGraph.Edge := ⟨(0, 4), by decide⟩
  let e14 : unicyclicFiveEdgeGraph.Edge := ⟨(1, 4), by decide⟩
  let e24 : unicyclicFiveEdgeGraph.Edge := ⟨(2, 4), by decide⟩
  have hFY : unicyclicFiveEdgeGraph.eFY = e04 := rfl
  have heps_nn : ∀ e : unicyclicFiveEdgeGraph.Edge, 0 ≤ unicyclicFiveEdgeEps e := by
    intro ⟨p, hp⟩; fin_cases hp <;> norm_num [unicyclicFiveEdgeEps]
  have heps_nonFY_ge1 : ∀ e : unicyclicFiveEdgeGraph.NonFYEdge, 1 ≤ unicyclicFiveEdgeEps e.1 := by
    intro ⟨⟨p, hp⟩, hne⟩
    fin_cases hp <;> norm_num [unicyclicFiveEdgeEps]
  -- Connectivity of `unicyclicFiveEdgeGraph`
  have hconn : unicyclicFiveEdgeGraph.IsConnected := by
    have h02 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
      (fun e => e.1.2) (Finset.mem_univ e02)
    have h03 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
      (fun e => e.1.2) (Finset.mem_univ e03)
    have h04 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
      (fun e => e.1.2) (Finset.mem_univ e04)
    have h14 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
      (fun e => e.1.2) (Finset.mem_univ e14)
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact undirReachable_trans h04 (undirReachable_symm h14)
      · exact h02
      · exact h03
      · exact h04
    intro u v
    exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
  -- `OPT_int = 6`
  have hoptInt : optInt unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) = 6 := by
    -- Explicit integer estimator achieving max cost 6
    let β0 : Fin 4 → unicyclicFiveEdgeGraph.Edge → ℤ := fun r e =>
      match r.val, e.1.1.val, e.1.2.val with
      | 0, 0, 4 => 1
      | 0, 1, 4 => -1
      | 1, 1, 4 => 1
      | 1, 2, 4 => -1
      | 2, 0, 2 => -1
      | 2, 0, 3 => 1
      | 3, 0, 2 => 1
      | 3, 0, 3 => -1
      | 3, 2, 4 => 1
      | _, _, _ => 0
    have hsum_univ : ∀ f : unicyclicFiveEdgeGraph.Edge → ℝ,
        (∑ e : unicyclicFiveEdgeGraph.Edge, f e) = f e02 + f e03 + f e04 + f e14 + f e24 := by
      intro f
      have hU : (Finset.univ : Finset unicyclicFiveEdgeGraph.Edge) = {e02, e03, e04, e14, e24} := by
        ext ⟨p, hp⟩
        fin_cases hp <;> simp [e02, e03, e04, e14, e24]
      rw [hU]
      have hne : e02 ≠ e03 ∧ e02 ≠ e04 ∧ e02 ≠ e14 ∧ e02 ≠ e24 ∧
          e03 ≠ e04 ∧ e03 ≠ e14 ∧ e03 ≠ e24 ∧ e04 ≠ e14 ∧ e04 ≠ e24 ∧ e14 ≠ e24 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro h; have := congrArg Subtype.val h; revert this; decide)
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2, or_self, not_false_eq_true]
      ring
    have hβ0_feas : IsFeasibleInt unicyclicFiveEdgeGraph β0 := by
      constructor
      · intro r
        rw [isUnbiased_iff_isUnitFlow]
        intro w
        rw [hsum_univ, hsum_univ]
        fin_cases r <;> fin_cases w <;>
          simp [β0, e02, e03, e04, e14, e24]
      · rw [isConservedLin_iff]
        intro ⟨p, hp⟩
        fin_cases hp <;>
          (simp [β0, SpanGraph.eFY, Fin.sum_univ_four, Subtype.ext_iff]; try decide)
    have hβ0_cost : maxRowErr (by omega) unicyclicFiveEdgeEps (fun r e => (β0 r e : ℝ)) = 6 := by
      have hr0 : weightedL1 unicyclicFiveEdgeEps (fun e => (β0 0 e : ℝ)) = 6 := by
        unfold weightedL1; rw [hsum_univ]; simp [β0, e02, e03, e04, e14, e24, unicyclicFiveEdgeEps]; norm_num
      have hr1 : weightedL1 unicyclicFiveEdgeEps (fun e => (β0 1 e : ℝ)) = 2 := by
        unfold weightedL1; rw [hsum_univ]; simp [β0, e02, e03, e04, e14, e24, unicyclicFiveEdgeEps]; norm_num
      have hr2 : weightedL1 unicyclicFiveEdgeEps (fun e => (β0 2 e : ℝ)) = 3 := by
        unfold weightedL1; rw [hsum_univ]; simp [β0, e02, e03, e04, e14, e24, unicyclicFiveEdgeEps]; norm_num
      have hr3 : weightedL1 unicyclicFiveEdgeEps (fun e => (β0 3 e : ℝ)) = 4 := by
        unfold weightedL1; rw [hsum_univ]; simp [β0, e02, e03, e04, e14, e24, unicyclicFiveEdgeEps]; norm_num
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun r _ => ?_
        fin_cases r
        · exact hr0.le
        · exact hr1.le.trans (by norm_num)
        · exact hr2.le.trans (by norm_num)
        · exact hr3.le.trans (by norm_num)
      · exact hr0 ▸ Finset.le_sup' (fun r : Fin 4 => weightedL1 unicyclicFiveEdgeEps (fun e => (β0 r e : ℝ)))
          (Finset.mem_univ (0 : Fin 4))
    have hlower : ∀ β : Fin 4 → unicyclicFiveEdgeGraph.Edge → ℤ,
        IsFeasibleInt unicyclicFiveEdgeGraph β →
        6 ≤ maxRowErr (by omega) unicyclicFiveEdgeEps (fun r e => (β r e : ℝ)) := by
      intro β hβ
      have hsum_fy : (∑ r : Fin 4, (β r e04 : ℝ)) = 1 := by
        simpa [hFY] using (isConservedLin_iff _ _).mp hβ.2 e04
      have hex_r0 : ∃ r0 : Fin 4, β r0 e04 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : (∑ r : Fin 4, (β r e04 : ℝ)) = 0 := by simp [hall]
        linarith
      obtain ⟨r0, hr0_ne⟩ := hex_r0
      have hfy_ge5 : (5 : ℝ) ≤ unicyclicFiveEdgeEps e04 * |(β r0 e04 : ℝ)| := by
        have habs_int : (1 : ℤ) ≤ |β r0 e04| := Int.one_le_abs hr0_ne
        have habs_r : (1 : ℝ) ≤ |(β r0 e04 : ℝ)| := by exact_mod_cast habs_int
        have he04 : unicyclicFiveEdgeEps e04 = 5 := by simp [unicyclicFiveEdgeEps, e04]
        rw [he04]; linarith
      have hnonfy_ge1 : (1 : ℝ) ≤
          ∑ e : unicyclicFiveEdgeGraph.NonFYEdge, unicyclicFiveEdgeEps e.1 * |(β r0 e.1 : ℝ)| := by
        have hdist_le := (contracted_lower_bound_nonneg (by omega) unicyclicFiveEdgeGraph hconn
          unicyclicFiveEdgeEps heps_nn _ hβ).2.1 r0
        have hdist_ge1 : (1 : ℝ) ≤ contractedDist unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega)
            (contractMap (by omega) r0.castSucc) (contractMap (by omega) r0.succ) := by
          have : Fintype (Finset.univ : Finset unicyclicFiveEdgeGraph.NonFYEdge) :=
            Finset.fintypeCoeSort Finset.univ
          have hno := undir_noNegCycle (contractedSrc unicyclicFiveEdgeGraph (by omega))
            (contractedDst unicyclicFiveEdgeGraph (by omega))
            (fun e => unicyclicFiveEdgeEps e.1) (fun e => heps_nn e.1) Finset.univ
          obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno
            (contracted_connected (by omega) unicyclicFiveEdgeGraph hconn _ _)).1
          unfold contractedDist undirDistOn
          rw [← hqw]
          have hwalk_ge1 : ∀ {u v : Fin 4}
              (w : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset unicyclicFiveEdgeGraph.NonFYEdge) =>
                  contractedSrc unicyclicFiveEdgeGraph (by omega) e.1)
                  (fun e => contractedDst unicyclicFiveEdgeGraph (by omega) e.1))
                (undirArcDst (fun e : (Finset.univ : Finset unicyclicFiveEdgeGraph.NonFYEdge) =>
                  contractedSrc unicyclicFiveEdgeGraph (by omega) e.1)
                  (fun e => contractedDst unicyclicFiveEdgeGraph (by omega) e.1)) u v),
              u ≠ v → (1 : ℝ) ≤ w.weight (fun a => unicyclicFiveEdgeEps a.1.1.1) := by
            intro u v w huv
            cases w with
            | nil _ => exact absurd rfl huv
            | cons a _ _ rest =>
              simp only [DirWalk.weight]
              have h1 := heps_nonFY_ge1 a.1.1
              have h2 := undirWalk_weight_nonneg
                (fun e : (Finset.univ : Finset unicyclicFiveEdgeGraph.NonFYEdge) =>
                  unicyclicFiveEdgeEps e.1.1) (fun e => heps_nn e.1.1) rest
              linarith
          exact hwalk_ge1 q (contractMap_adj_ne (n := 4) (by omega) r0)
        exact hdist_ge1.trans hdist_le
      have hrow_ge6 : (6 : ℝ) ≤ weightedL1 unicyclicFiveEdgeEps (fun e => (β r0 e : ℝ)) := by
        unfold weightedL1
        have h2 := sum_nonFY_eq_sum_erase unicyclicFiveEdgeGraph
          (fun e => unicyclicFiveEdgeEps e * |(β r0 e : ℝ)|)
        have hfy5 : (5 : ℝ) ≤ unicyclicFiveEdgeEps unicyclicFiveEdgeGraph.eFY *
            |(β r0 unicyclicFiveEdgeGraph.eFY : ℝ)| := hfy_ge5
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ unicyclicFiveEdgeGraph.eFY), ← h2]
        linarith
      exact hrow_ge6.trans (Finset.le_sup'
        (fun r : Fin 4 => weightedL1 unicyclicFiveEdgeEps (fun e => (β r e : ℝ)))
        (Finset.mem_univ r0))
    unfold optInt
    apply le_antisymm
    · exact csInf_le ⟨6, fun c ⟨β, hβ, hc⟩ => hc ▸ hlower β hβ⟩ ⟨β0, hβ0_feas, hβ0_cost⟩
    · exact le_csInf ⟨6, β0, hβ0_feas, hβ0_cost⟩ (fun c ⟨β, hβ, hc⟩ => hc ▸ hlower β hβ)
  -- `OPT_tree = 7`
  have hoptTree : optTree unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) = 7 := by
    let T0 : Finset unicyclicFiveEdgeGraph.Edge := {e02, e03, e04, e14}
    have hT0_conn : UndirConnected (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) T0 := by
      have h02 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) (by simp [T0] : e02 ∈ T0)
      have h03 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) (by simp [T0] : e03 ∈ T0)
      have h04 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) (by simp [T0] : e04 ∈ T0)
      have h14 := undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) (by simp [T0] : e14 ∈ T0)
      have h0v : ∀ v : Fin 5, UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
          (fun e => e.1.2) T0 0 v := by
        intro v; fin_cases v
        · exact undirReachable_refl _ _ _ _
        · exact undirReachable_trans h04 (undirReachable_symm h14)
        · exact h02
        · exact h03
        · exact h04
      intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
    have hT0_tree : IsFYSpanningTree unicyclicFiveEdgeGraph T0 :=
      ⟨by simp [T0, hFY], hT0_conn, by decide⟩
    -- Compute `treeCost` of `T0` using `treeFlowEst_feasible`: `weightedL1` of simple paths in `T0`!
    have hT0_cost_le : treeCost unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) T0 ≤ 7 := by
      have hfe := (treeFlowEst_feasible (by omega) unicyclicFiveEdgeGraph hT0_tree unicyclicFiveEdgeEps).2.2.2
      rw [← hfe]
      -- Each `treePathEdges` subset of `T0` avoids edges not on the explicit path
      have hpath_le : ∀ (r : Fin 4) (P : Finset unicyclicFiveEdgeGraph.Edge),
          P ⊆ T0 →
          UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2) P
            r.castSucc r.succ →
          (∑ e ∈ treePathEdges unicyclicFiveEdgeGraph T0 r.castSucc r.succ, unicyclicFiveEdgeEps e) ≤
            ∑ e ∈ P, unicyclicFiveEdgeEps e := by
        intro r P hPT hP
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          classical
          have hnot := (Finset.mem_filter.mp he).2
          by_contra heP
          have hsub : P ⊆ T0.erase e := fun x hx =>
            Finset.mem_erase.mpr ⟨fun hxe => heP (hxe ▸ hx), hPT hx⟩
          exact hnot (undirReachable_mono hsub hP)
        · intro e _ _; exact heps_nn e
      rw [hfe]
      refine Finset.sup'_le _ _ fun r _ => ?_
      fin_cases r
      · -- (0, 1): path {e04, e14} weight 6
        have hP : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e04, e14} 0 1 :=
          undirReachable_trans
            (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
              (Finset.mem_insert_self e04 {e14}))
            (undirReachable_symm (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
              (fun e => e.1.2) (Finset.mem_insert_of_mem (Finset.mem_singleton_self e14))))
        calc _ ≤ ∑ e ∈ ({e04, e14} : Finset unicyclicFiveEdgeGraph.Edge), unicyclicFiveEdgeEps e :=
              hpath_le 0 {e04, e14} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
          _ = 6 := by simp [unicyclicFiveEdgeEps, e04, e14]; norm_num
          _ ≤ 7 := by norm_num
      · -- (1, 2): path {e14, e04, e02} weight 7
        have h14p : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e14, e04, e02} 1 4 :=
          undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            (Finset.mem_insert_self e14 {e04, e02})
        have h04p : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e14, e04, e02} 0 4 :=
          undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self e04 {e02}))
        have h02p : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e14, e04, e02} 0 2 :=
          undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self e02)))
        have hP : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e14, e04, e02} 1 2 :=
          undirReachable_trans h14p (undirReachable_trans (undirReachable_symm h04p) h02p)
        calc _ ≤ ∑ e ∈ ({e14, e04, e02} : Finset unicyclicFiveEdgeGraph.Edge), unicyclicFiveEdgeEps e :=
              hpath_le 1 {e14, e04, e02} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
          _ = 7 := by simp [unicyclicFiveEdgeEps, e14, e04, e02]; norm_num
      · -- (2, 3): path {e02, e03} weight 3
        have hP : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e02, e03} 2 3 :=
          undirReachable_trans
            (undirReachable_symm (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
              (fun e => e.1.2) (Finset.mem_insert_self e02 {e03})))
            (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self e03)))
        calc _ ≤ ∑ e ∈ ({e02, e03} : Finset unicyclicFiveEdgeGraph.Edge), unicyclicFiveEdgeEps e :=
              hpath_le 2 {e02, e03} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
          _ = 3 := by simp [unicyclicFiveEdgeEps, e02, e03]; norm_num
          _ ≤ 7 := by norm_num
      · -- (3, 4): path {e03, e04} weight 7
        have hP : UndirReachable (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
            {e03, e04} 3 4 :=
          undirReachable_trans
            (undirReachable_symm (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1)
              (fun e => e.1.2) (Finset.mem_insert_self e03 {e04})))
            (undirReachable_edge (fun e : unicyclicFiveEdgeGraph.Edge => e.1.1) (fun e => e.1.2)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self e04)))
        calc _ ≤ ∑ e ∈ ({e03, e04} : Finset unicyclicFiveEdgeGraph.Edge), unicyclicFiveEdgeEps e :=
              hpath_le 3 {e03, e04} (by intro x hx; simp [T0] at hx ⊢; tauto) hP
          _ = 7 := by simp [unicyclicFiveEdgeEps, e03, e04]; norm_num
    -- Lower bound: every `T ∈ T_FY` has `7 ≤ treeCost T`
    have htree_lower : ∀ T : Finset unicyclicFiveEdgeGraph.Edge,
        IsFYSpanningTree unicyclicFiveEdgeGraph T →
        7 ≤ treeCost unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) T := by
      intro T hT
      have he03_T : e03 ∈ T := by
        by_contra hnot
        obtain ⟨p⟩ := hT.2.1 0 3
        have hne : (0 : Fin 5) ≠ 3 := by decide
        have hwalk_no3 : ∀ {u v : Fin 5}
            (w : DirWalk
              (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
              (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) u v),
            u ≠ 3 → v ≠ 3 := by
          intro u v w hu3
          induction w with
          | nil _ => exact hu3
          | @cons x y z a hs hd rest ih =>
            apply ih
            rcases a with ⟨⟨⟨e, heG⟩, heT⟩, b⟩
            have hne03 : e ≠ (0, 3) := fun h => hnot (by
              have heq : (⟨e, heG⟩ : unicyclicFiveEdgeGraph.Edge) = e03 := Subtype.ext h
              exact heq ▸ heT)
            fin_cases heG <;> (try exact absurd rfl hne03) <;>
              cases b <;> simp only [undirArcDst] at hd <;> rw [← hd] <;> decide
        exact hwalk_no3 p hne rfl
      have he14_T : e14 ∈ T := by
        by_contra hnot
        obtain ⟨p⟩ := hT.2.1 0 1
        have hne : (0 : Fin 5) ≠ 1 := by decide
        have hwalk_no1 : ∀ {u v : Fin 5}
            (w : DirWalk
              (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
              (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) u v),
            u ≠ 1 → v ≠ 1 := by
          intro u v w hu1
          induction w with
          | nil _ => exact hu1
          | @cons x y z a hs hd rest ih =>
            apply ih
            rcases a with ⟨⟨⟨e, heG⟩, heT⟩, b⟩
            have hne14 : e ≠ (1, 4) := fun h => hnot (by
              have heq : (⟨e, heG⟩ : unicyclicFiveEdgeGraph.Edge) = e14 := Subtype.ext h
              exact heq ▸ heT)
            fin_cases heG <;> (try exact absurd rfl hne14) <;>
              cases b <;> simp only [undirArcDst] at hd <;> rw [← hd] <;> decide
        exact hwalk_no1 p hne rfl
      have hcase : e24 ∉ T ∨ e02 ∉ T := by
        by_contra hboth
        push Not at hboth
        have huniv : Finset.univ ⊆ T := by
          intro ⟨e, heG⟩ _
          fin_cases heG
          · exact hboth.2
          · exact he03_T
          · exact hT.1
          · exact he14_T
          · exact hboth.1
        have h5 : 5 ≤ T.card := by
          calc 5 = (Finset.univ : Finset unicyclicFiveEdgeGraph.Edge).card := by decide
            _ ≤ T.card := Finset.card_le_card huniv
        have := hT.2.2; omega
      rcases hcase with hno24 | hno02
      · -- `T = T0`: explicit simple walk `3 → 0 → 4` in `T0` has `treeFlow_eq_simple_walkFlow` weight `7`!
        have hTeq : T = T0 := by
          apply Finset.eq_of_subset_of_card_le
          · intro ⟨e, heG⟩ heT
            fin_cases heG <;> simp [T0, e02, e03, e04, e14]
            exact absurd heT hno24
          · rw [hT.2.2]; decide
        subst hTeq
        let p : DirWalk
            (undirArcSrc (fun e : T0 => e.1.1.1) (fun e : T0 => e.1.1.2))
            (undirArcDst (fun e : T0 => e.1.1.1) (fun e : T0 => e.1.1.2)) 3 4 :=
          .cons (⟨e03, by simp [T0]⟩, false) rfl rfl
            (.cons (⟨e04, by simp [T0]⟩, true) rfl rfl (.nil 4))
        have hnd : p.support.Nodup := by decide
        obtain ⟨hfl, habs⟩ := treeFlow_eq_simple_walkFlow unicyclicFiveEdgeGraph hT 3 4 p hnd
        have he03_in : e03 ∈ treePathEdges unicyclicFiveEdgeGraph T0 3 4 := by
          have h1 := hfl e03
          have h2 := habs e03
          have hne34 : e03 ≠ e04 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hval : undirWalkFlow (liftTreeWalk p) e03 = -1 := by
            simp [p, liftTreeWalk, DirWalk.mapArcs, undirWalkFlow, hne34]; rfl
          rw [h1, hval] at h2
          by_contra hnot
          simp [hnot] at h2
        have he04_in : e04 ∈ treePathEdges unicyclicFiveEdgeGraph T0 3 4 := by
          have h1 := hfl e04
          have h2 := habs e04
          have hne43 : e04 ≠ e03 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hval : undirWalkFlow (liftTreeWalk p) e04 = 1 := by
            simp [p, liftTreeWalk, DirWalk.mapArcs, undirWalkFlow, hne43]; rfl
          rw [h1, hval] at h2
          by_contra hnot
          simp [hnot] at h2
        have hsub : ({e03, e04} : Finset unicyclicFiveEdgeGraph.Edge) ⊆
            treePathEdges unicyclicFiveEdgeGraph T0 3 4 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum7 : (7 : ℝ) ≤ ∑ e ∈ treePathEdges unicyclicFiveEdgeGraph T0 3 4,
            unicyclicFiveEdgeEps e := by
          calc (7 : ℝ) = ∑ e ∈ ({e03, e04} : Finset unicyclicFiveEdgeGraph.Edge),
                unicyclicFiveEdgeEps e := by simp [unicyclicFiveEdgeEps, e03, e04]; norm_num
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => heps_nn e)
        exact hsum7.trans (Finset.le_sup'
          (fun r : Fin 4 => ∑ e ∈ treePathEdges unicyclicFiveEdgeGraph T0 r.castSucc r.succ,
            unicyclicFiveEdgeEps e) (Finset.mem_univ (3 : Fin 4)))
      · -- `T = T1`: explicit simple walk `2 → 4 → 0 → 3` in `T1` has `e03, e04` in `treePathEdges` (cost ≥ 7)
        let T1 : Finset unicyclicFiveEdgeGraph.Edge := {e03, e04, e14, e24}
        have hTeq : T = T1 := by
          apply Finset.eq_of_subset_of_card_le
          · intro ⟨e, heG⟩ heT
            fin_cases heG <;> simp [T1, e03, e04, e14, e24]
            exact absurd heT hno02
          · rw [hT.2.2]; decide
        subst hTeq
        let p : DirWalk
            (undirArcSrc (fun e : T1 => e.1.1.1) (fun e : T1 => e.1.1.2))
            (undirArcDst (fun e : T1 => e.1.1.1) (fun e : T1 => e.1.1.2)) 2 3 :=
          .cons (⟨e24, by simp [T1]⟩, true) rfl rfl
            (.cons (⟨e04, by simp [T1]⟩, false) rfl rfl
              (.cons (⟨e03, by simp [T1]⟩, true) rfl rfl (.nil 3)))
        have hnd : p.support.Nodup := by decide
        obtain ⟨hfl, habs⟩ := treeFlow_eq_simple_walkFlow unicyclicFiveEdgeGraph hT 2 3 p hnd
        have he03_in : e03 ∈ treePathEdges unicyclicFiveEdgeGraph T1 2 3 := by
          have h1 := hfl e03
          have h2 := habs e03
          have hne1 : e03 ≠ e24 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hne2 : e03 ≠ e04 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hval : undirWalkFlow (liftTreeWalk p) e03 = 1 := by
            simp [p, liftTreeWalk, DirWalk.mapArcs, undirWalkFlow, hne1, hne2]; rfl
          rw [h1, hval] at h2
          by_contra hnot
          simp [hnot] at h2
        have he04_in : e04 ∈ treePathEdges unicyclicFiveEdgeGraph T1 2 3 := by
          have h1 := hfl e04
          have h2 := habs e04
          have hne1 : e04 ≠ e24 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hne2 : e04 ≠ e03 := by intro h; have := congrArg Subtype.val h; revert this; decide
          have hval : undirWalkFlow (liftTreeWalk p) e04 = -1 := by
            simp [p, liftTreeWalk, DirWalk.mapArcs, undirWalkFlow, hne1, hne2]; rfl
          rw [h1, hval] at h2
          by_contra hnot
          simp [hnot] at h2
        have hsub : ({e03, e04} : Finset unicyclicFiveEdgeGraph.Edge) ⊆
            treePathEdges unicyclicFiveEdgeGraph T1 2 3 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum7 : (7 : ℝ) ≤ ∑ e ∈ treePathEdges unicyclicFiveEdgeGraph T1 2 3,
            unicyclicFiveEdgeEps e := by
          calc (7 : ℝ) = ∑ e ∈ ({e03, e04} : Finset unicyclicFiveEdgeGraph.Edge),
                unicyclicFiveEdgeEps e := by simp [unicyclicFiveEdgeEps, e03, e04]; norm_num
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => heps_nn e)
        exact hsum7.trans (Finset.le_sup'
          (fun r : Fin 4 => ∑ e ∈ treePathEdges unicyclicFiveEdgeGraph T1 r.castSucc r.succ,
            unicyclicFiveEdgeEps e) (Finset.mem_univ (2 : Fin 4)))
    have hT0_eq7 : treeCost unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (by omega) T0 = 7 :=
      le_antisymm hT0_cost_le (htree_lower T0 hT0_tree)
    unfold optTree
    apply le_antisymm
    · exact csInf_le ⟨7, fun c ⟨T, hT, hc⟩ => hc ▸ htree_lower T hT⟩ ⟨T0, hT0_tree, hT0_eq7⟩
    · exact le_csInf ⟨7, T0, hT0_tree, hT0_eq7⟩ (fun c ⟨T, hT, hc⟩ => hc ▸ htree_lower T hT)
  exact ⟨hconn, hoptInt, hoptTree⟩

/-! ### 4. Proof of Compared Theorem 4 (Main Theorem A) -/

/-- Theorem 4 (Main Theorem A: Contracted-MST Constructive Upper Bound & 5-Edge Separation). -/
theorem contracted_mst_upper_bound_and_separation
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e)
    (T' : Finset G.NonFYEdge)
    (hMST : IsContractedMST G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T') :
    (0 ≤ deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      IsFYSpanningTree G (liftContractedTree G T') ∧
      (∑ e ∈ T', ε e.1) ≤
        (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        ((n : ℝ) - 1) / (n : ℝ) *
          (∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ))) ∧
    ((∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α →
        optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (liftContractedTree G T') ∧
        treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (liftContractedTree G T') ≤
          ε G.eFY + ∑ e ∈ T', ε e.1 ∧
        ε G.eFY + ∑ e ∈ T', ε e.1 ≤
          (∑ r : Fin n, weightedL1 ε (α r)) -
            deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
        (∑ r : Fin n, weightedL1 ε (α r)) -
            deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
          (n : ℝ) * maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε α -
            deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
      optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤ ε G.eFY + ∑ e ∈ T', ε e.1 ∧
      ε G.eFY + ∑ e ∈ T', ε e.1 ≤
        (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) -
          deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
    ((∀ e : G.Edge, 0 < ε e) →
      0 < deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      deltaAvg G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        deltaMax G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) <
        (n : ℝ) * optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
    (unicyclicFiveEdgeGraph.IsConnected ∧
      optInt unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (Nat.zero_lt_succ 3) = 6 ∧
      optTree unicyclicFiveEdgeGraph unicyclicFiveEdgeEps (Nat.zero_lt_succ 3) = 7) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_nn : ∀ r : Fin n, 0 ≤ contractedDist G ε (by omega)
      (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) := fun r =>
    undirDistOn_nonneg (contractedSrc G (by omega)) (contractedDst G (by omega))
      (fun e => ε e.1) (fun e => hε e.1) Finset.univ
      (contracted_connected (by omega) G hconn _ _)
  have havg_nn : 0 ≤ deltaAvg G ε (by omega) :=
    div_nonneg (Finset.sum_nonneg fun r _ => hd_nn r) (le_of_lt hn_pos)
  have havg_le_max : deltaAvg G ε (by omega) ≤ deltaMax G ε (by omega) := by
    unfold deltaAvg deltaMax
    rw [div_le_iff₀ hn_pos]
    calc (∑ r : Fin n, contractedDist G ε (by omega)
            (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ))
        ≤ ∑ _ : Fin n, Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun r : Fin n => contractedDist G ε (by omega)
              (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) :=
          Finset.sum_le_sum fun r _ => Finset.le_sup'
            (fun s : Fin n => contractedDist G ε (by omega)
              (contractMap (by omega) s.castSucc) (contractMap (by omega) s.succ)) (Finset.mem_univ r)
      _ = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _ * (n : ℝ) := by simp [mul_comm]
  have hT_tree : IsFYSpanningTree G (liftContractedTree G T') :=
    liftContractedTree_isFYSpanningTree (by omega) G hMST.1
  have hwT' := contracted_mst_weight_le_sum_sub_deltaMax hn G hconn ε hε T' hMST
  have hslack_ratio :
      (∑ r : Fin n, contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) -
        deltaMax G ε (by omega) ≤
      ((n : ℝ) - 1) / (n : ℝ) *
        (∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) := by
    have hrew : ((n : ℝ) - 1) / (n : ℝ) *
        (∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) =
        (∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) -
        deltaAvg G ε (by omega) := by
      unfold deltaAvg; field_simp
    rw [hrew]; linarith
  obtain ⟨⟨Tstar, hTstar, hoptTree_eq⟩, _, _, hint_le_tree⟩ := opt_chain_nonneg hn G hconn ε hε
  have hoptTree_le_T : optTree G ε (by omega) ≤ treeCost G ε (by omega) (liftContractedTree G T') := by
    unfold optTree
    apply csInf_le
    · refine ⟨0, fun c ⟨S, _, hc⟩ => hc ▸ ?_⟩
      exact le_trans (Finset.sum_nonneg fun e _ => hε e)
        (Finset.le_sup' (fun r : Fin n => ∑ e ∈ treePathEdges G S r.castSucc r.succ, ε e)
          (Finset.mem_univ ⟨0, by omega⟩))
    · exact ⟨liftContractedTree G T', hT_tree, rfl⟩
  have hTcost_le : treeCost G ε (by omega) (liftContractedTree G T') ≤ ε G.eFY + ∑ e ∈ T', ε e.1 := by
    rw [← liftContractedTree_sum_eq G ε T']
    exact treeCost_le_sum_tree (by omega) G ε hε (liftContractedTree G T')
  have hper_alpha : ∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α →
      optInt G ε (by omega) ≤ optTree G ε (by omega) ∧
      optTree G ε (by omega) ≤ treeCost G ε (by omega) (liftContractedTree G T') ∧
      treeCost G ε (by omega) (liftContractedTree G T') ≤ ε G.eFY + ∑ e ∈ T', ε e.1 ∧
      ε G.eFY + ∑ e ∈ T', ε e.1 ≤
        (∑ r : Fin n, weightedL1 ε (α r)) - deltaMax G ε (by omega) ∧
      (∑ r : Fin n, weightedL1 ε (α r)) - deltaMax G ε (by omega) ≤
        (n : ℝ) * maxRowErr (by omega) ε α - deltaMax G ε (by omega) := by
    intro α hα
    obtain ⟨_, _, htot⟩ := contracted_lower_bound_nonneg hn G hconn ε hε α hα
    have hsum_le : (∑ r : Fin n, weightedL1 ε (α r)) ≤ (n : ℝ) * maxRowErr (by omega) ε α := by
      calc (∑ r : Fin n, weightedL1 ε (α r))
          ≤ ∑ _ : Fin n, maxRowErr (by omega) ε α :=
            Finset.sum_le_sum fun r _ =>
              Finset.le_sup' (fun s : Fin n => weightedL1 ε (α s)) (Finset.mem_univ r)
        _ = (n : ℝ) * maxRowErr (by omega) ε α := by simp
    exact ⟨hint_le_tree, hoptTree_le_T, hTcost_le, by linarith, by linarith⟩
  have hopt_to_opt : ε G.eFY + ∑ e ∈ T', ε e.1 ≤
      (n : ℝ) * optFrac G ε (by omega) - deltaMax G ε (by omega) := by
    have hne_frac : ({c : ℝ | ∃ α, IsFeasibleFrac G α ∧ maxRowErr (by omega) ε α = c}).Nonempty := by
      obtain ⟨hu, hc, _, hm⟩ := treeFlowEst_feasible (by omega) G hT_tree ε
      exact ⟨treeCost G ε (by omega) (liftContractedTree G T'),
        fun r e => (treeFlowEst G (liftContractedTree G T') r e : ℝ),
        ⟨fun r => (isUnbiased_iff_isUnitFlow G r _).mpr (hu r), (isConservedLin_iff G _).mpr hc⟩, hm⟩
    have hdiv : (ε G.eFY + (∑ e ∈ T', ε e.1) + deltaMax G ε (by omega)) / (n : ℝ) ≤
        optFrac G ε (by omega) := by
      unfold optFrac
      refine le_csInf hne_frac ?_
      rintro c ⟨α, hα, rfl⟩
      rw [div_le_iff₀ hn_pos]
      have hpa := hper_alpha α hα
      linarith
    rw [div_le_iff₀ hn_pos] at hdiv
    linarith
  have hpart3 : (∀ e : G.Edge, 0 < ε e) →
      0 < deltaAvg G ε (by omega) ∧
      deltaAvg G ε (by omega) ≤ deltaMax G ε (by omega) ∧
      optInt G ε (by omega) ≤ optTree G ε (by omega) ∧
      optTree G ε (by omega) < (n : ℝ) * optFrac G ε (by omega) := by
    intro hεpos
    have hd_pos : ∀ r : Fin n, 0 < contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) := fun r =>
      undirDistOn_pos (contractedSrc G (by omega)) (contractedDst G (by omega))
        (fun e => ε e.1) (fun e => hεpos e.1) Finset.univ
        (contracted_connected (by omega) G hconn _ _) (contractMap_adj_ne hn r)
    have havg_pos : 0 < deltaAvg G ε (by omega) := by
      unfold deltaAvg
      exact div_pos (Finset.sum_pos (fun r _ => hd_pos r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hn_pos
    exact ⟨havg_pos, havg_le_max, hint_le_tree, by linarith⟩
  exact ⟨⟨havg_nn, havg_le_max, hT_tree, hwT', hslack_ratio⟩,
    ⟨hper_alpha, hint_le_tree, hoptTree_le_T.trans hTcost_le, hopt_to_opt, by linarith⟩,
    hpart3, unicyclicFiveEdge_separation⟩

end IntervalFlowRoundingGap
