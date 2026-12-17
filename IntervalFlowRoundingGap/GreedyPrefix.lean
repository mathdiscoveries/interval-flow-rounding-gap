/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.GreedyPrefixHelpers

/-!
# Exact Worst-Case Suboptimality and Incompleteness of Greedy Cumulative-Prefix Derivation
(`IntervalFlowRoundingGap.GreedyPrefix`)

Proves Compared Theorem 8 (`greedy_prefix_suboptimality_and_incompleteness`).
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 4. Theorem 8 Proof -/

private lemma greedyTrailingAtomic_self {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    greedyTrailingAtomic G r r.val r.isLt = some [] := by
  have h : ∀ (l : ℕ) (hl : l < n), l = r.val → greedyTrailingAtomic G r l hl = some [] := by
    intro l hl hlr
    cases l with
    | zero => rfl
    | succ j =>
      unfold greedyTrailingAtomic
      have hnot : ¬ r.val < j + 1 := by omega
      simp [hnot]
  exact h r.val r.isLt rfl

/-- Theorem 8 (Exact Symbolic Worst-Case Suboptimality & Incompleteness of Greedy Cumulative-Prefix
Derivation). -/
theorem greedy_prefix_suboptimality_and_incompleteness
    (n : ℕ) (εMin εMax : ℝ) (hεMin : 0 < εMin) (hε : εMin ≤ εMax) :
    (∀ hn3 : 3 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one)⟩
      let ε1 : (prefixFinalWitnessGraph n hn3).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixFinalWitnessEps n hn3 εMin εMax else fun _e => εMin
      (∀ (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (vLast, Fin.last n) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε rLast = some err →
        err / undirDist G ε vLast (Fin.last n) ≤ max 1 ((εMax / εMin + 1) / 3)) ∧
      ((prefixFinalWitnessGraph n hn3).IsConnected ∧
        IsPrefixQuarterGraph (prefixFinalWitnessGraph n hn3) ∧
        (vLast, Fin.last n) ∉ (prefixFinalWitnessGraph n hn3).edges ∧
        (∀ e, εMin ≤ ε1 e ∧ ε1 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (prefixFinalWitnessGraph n hn3) ε1 rLast = some err ∧
          err / undirDist (prefixFinalWitnessGraph n hn3) ε1 vLast (Fin.last n) =
            max 1 ((εMax / εMin + 1) / 3))) ∧
    (∀ hn4 : 4 ≤ n,
      let r2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hn4⟩
      let ε2 : (prefixMidWitnessGraph n hn4).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixMidWitnessEps n hn4 εMin εMax else fun _e => εMin
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε r = some err →
        err / undirDist G ε r.castSucc r.succ ≤ max 1 ((εMax / εMin) / 2)) ∧
      ((prefixMidWitnessGraph n hn4).IsConnected ∧
        IsPrefixQuarterGraph (prefixMidWitnessGraph n hn4) ∧
        (r2.castSucc, r2.succ) ∉ (prefixMidWitnessGraph n hn4).edges ∧
        (∀ e, εMin ≤ ε2 e ∧ ε2 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (prefixMidWitnessGraph n hn4) ε2 r2 = some err ∧
          err / undirDist (prefixMidWitnessGraph n hn4) ε2 r2.castSucc r2.succ =
            max 1 ((εMax / εMin) / 2))) ∧
    (∀ hn3 : 3 ≤ n,
      let hn2 : 2 ≤ n := Nat.le_trans (Nat.le_succ 2) hn3
      (suffixStarGraph n hn2).IsConnected ∧
      ∀ r : Fin n, r.val + 1 < n →
        (r.castSucc, r.succ) ∉ (suffixStarGraph n hn2).edges ∧
        (∃ α : (suffixStarGraph n hn2).Edge → ℝ,
          IsUnbiased (suffixStarGraph n hn2) r α ∧
          ∀ e : (suffixStarGraph n hn2).Edge,
            α e = (if e.1 = (r.castSucc, Fin.last n) then (1 : ℝ) else 0) -
                  (if e.1 = (r.succ, Fin.last n) then 1 else 0)) ∧
        greedyPrefixEdges (suffixStarGraph n hn2) r = none) ∧
    (∀ hn4 : 4 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one)⟩
      let ε3 : (generalPrefixWitnessGraph n hn4).Edge → ℝ :=
        generalPrefixWitnessEps n hn4 εMin εMax
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε r = some err →
        err / undirDist G ε r.castSucc r.succ ≤ ((n : ℝ) / 2) * (εMax / εMin)) ∧
      ((generalPrefixWitnessGraph n hn4).IsConnected ∧
        (vLast, Fin.last n) ∉ (generalPrefixWitnessGraph n hn4).edges ∧
        (∀ e, εMin ≤ ε3 e ∧ ε3 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (generalPrefixWitnessGraph n hn4) ε3 rLast = some err ∧
          err / undirDist (generalPrefixWitnessGraph n hn4) ε3 vLast (Fin.last n) =
            ((n : ℝ) / 2) * (εMax / εMin))) := by
  have hεMax_pos : 0 < εMax := lt_of_lt_of_le hεMin hε
  -- Helper: any prefix-plus-quarter graph with `(r, r+1)` missing has 0-separation across `{v ≤ r}`
  have hzero_sep : ∀ {G : SpanGraph n} (_ : IsPrefixQuarterGraph G) (r : Fin n),
      (r.castSucc, r.succ) ∉ G.edges →
      ∀ e : G.Edge, ((e.1.1.val ≤ r.val ∧ ¬ e.1.2.val ≤ r.val) ∨
        (¬ e.1.1.val ≤ r.val ∧ e.1.2.val ≤ r.val)) → e.1.1 = 0 := by
    intro G hpq r hmiss e hcr
    have hlt := G.src_lt_dst e.1 e.2
    simp only [Fin.lt_def] at hlt
    rcases hpq e.1 e.2 with h0 | hatom
    · exact h0
    · rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : e.1 = (r.castSucc, r.succ) := by
          apply Prod.ext <;> ext <;> simp <;> omega
        exact absurd (heq ▸ e.2) hmiss
      · omega
  -- Helper: `undirDist` attainment for connected `G` and `ε ≥ εMin`
  have hdist_walk : ∀ (G : SpanGraph n) (_ : G.IsConnected) (ε : G.Edge → ℝ)
      (_ : ∀ e, εMin ≤ ε e) (u v : Fin (n + 1)),
      ∃ p : DirWalk
        (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v,
        p.weight (fun a => ε a.1.1) = undirDist G ε u v := by
    intro G hconn ε hεge u v
    have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
    have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
      (fun e => le_trans (le_of_lt hεMin) (hεge e)) Finset.univ
    obtain ⟨p, _, hpw⟩ := (dirDist_attained _ _ _ hno (hconn u v)).1
    exact ⟨p, hpw⟩
  -- PART 1: Missing final period on prefix-plus-quarter graphs (`n ≥ 3`)
  have hpart1 : ∀ hn3 : 3 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3) Nat.zero_lt_one)⟩
      let ε1 : (prefixFinalWitnessGraph n hn3).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixFinalWitnessEps n hn3 εMin εMax else fun _e => εMin
      (∀ (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (vLast, Fin.last n) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε rLast = some err →
        err / undirDist G ε vLast (Fin.last n) ≤ max 1 ((εMax / εMin + 1) / 3)) ∧
      ((prefixFinalWitnessGraph n hn3).IsConnected ∧
        IsPrefixQuarterGraph (prefixFinalWitnessGraph n hn3) ∧
        (vLast, Fin.last n) ∉ (prefixFinalWitnessGraph n hn3).edges ∧
        (∀ e, εMin ≤ ε1 e ∧ ε1 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (prefixFinalWitnessGraph n hn3) ε1 rLast = some err ∧
          err / undirDist (prefixFinalWitnessGraph n hn3) ε1 vLast (Fin.last n) =
            max 1 ((εMax / εMin + 1) / 3)) := by
    intro hn3
    let rlast : Fin n := ⟨n - 1, by omega⟩
    have hcast_last : rlast.castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) := rfl
    have hsucc_last : rlast.succ = Fin.last n := by ext; simp [rlast]; omega
    constructor
    · intro G hconn hpq hmiss ε hεb err herr
      have hmiss' : (rlast.castSucc, rlast.succ) ∉ G.edges := by
        rwa [hcast_last, hsucc_last]
      unfold greedyPrefixErr greedyPrefixEdges at herr
      cases hcum : greedyCumAux G rlast.val (by omega) with
      | none => rw [hcum] at herr; simp at herr
      | some prior =>
        rw [hcum] at herr
        have hfind : greedyFindPrefixFrom G rlast (n - rlast.val) rlast.val (by omega) =
            some [G.eFY] := by
          have hrem : n - rlast.val = 1 := by simp [rlast]; omega
          have htr : greedyTrailingAtomic G rlast rlast.val (by omega) = some [] :=
            greedyTrailingAtomic_self G rlast
          have hpref_fy : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
            have : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) = (0, Fin.last n) :=
              Prod.ext rfl (by ext; simp [rlast]; omega)
            rw [this]; exact G.mem_eFY
          have heq_f : ∀ (k : ℕ) (hs : rlast.val + k = n), k = 1 →
              greedyFindPrefixFrom G rlast k rlast.val hs = some [G.eFY] := by
            intro k hs hk1; subst hk1
            unfold greedyFindPrefixFrom
            simp only [hpref_fy, ↓reduceDIte, htr]
            congr 1; congr 1
            exact Subtype.ext (Prod.ext rfl (by ext; simp [SpanGraph.eFY, rlast]; omega))
          exact heq_f (n - rlast.val) (by omega) hrem
        rw [hfind] at herr
        simp only [Option.map_some, Option.some.injEq, List.map_cons, List.sum_cons,
          List.append_nil] at herr
        -- Decompose shortest walk `p` from `n - 1` to `n` at vertex `0`
        obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) rlast.castSucc rlast.succ
        obtain ⟨p1, p2, hsplit⟩ := walk_split_at_zero (fun v : Fin (n + 1) => v.val ≤ rlast.val)
          (hzero_sep hpq rlast hmiss') p (by simp) (by simp)
        -- `p2` from `0` to `n` MUST use `eFY` (the unique edge incident to `n`!)
        have hp2_ge : ε G.eFY ≤ p2.weight (fun a => ε a.1.1) := by
          obtain ⟨a, ha, hcr⟩ := walk_crosses_cut (fun v : Fin (n + 1) => v ≠ Fin.last n) p2
            (by intro h; have := congrArg Fin.val h; simp at this; omega)
            (by rw [hsucc_last]; simp)
          have ha_fy : a.1.1 = G.eFY := by
            have hlt := G.src_lt_dst a.1.1.1 a.1.1.2
            simp only [Fin.lt_def] at hlt
            have hdst : a.1.1.1.2 = Fin.last n := by
              rcases hcr with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact not_not.mp h2
              · have := not_not.mp h1; have hv := congrArg Fin.val this; simp at hv; omega
            rcases hpq a.1.1.1 a.1.1.2 with h0 | hatom
            · apply Subtype.ext; exact Prod.ext h0 hdst
            · have heq : a.1.1.1 = (rlast.castSucc, rlast.succ) := by
                have hv := congrArg Fin.val hdst; simp at hv
                apply Prod.ext <;> ext <;> simp [rlast] <;> omega
              exact absurd (heq ▸ a.1.1.2) hmiss'
          have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hεb e).1)
            {G.eFY} p2 (fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨a, ha, ha_fy⟩)
            0 (Nat.zero_le _)
          simpa using hwt
        obtain ⟨C_L, hCL_nn, herrL_le, hside⟩ :=
          prefixQuarter_left_side_bound hpq rlast (by simp [rlast]; omega) hmiss'
            ε εMin εMax hεMin hεb prior hcum p1
        have hd_pos : 0 < undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) := by
          rw [← hcast_last, ← hsucc_last, ← hpw, hsplit]
          have h1 : 0 ≤ p1.weight (fun a => ε a.1.1) :=
            undirWalk_weight_nonneg _ (fun e => le_trans (le_of_lt hεMin) (hεb e.1).1) p1
          linarith [(hεb G.eFY).1]
        rw [div_le_iff₀ hd_pos, ← hcast_last, ← hsucc_last, ← hpw, hsplit, ← herr]
        rcases hside with h1 | h2
        · have hle1 : (1 : ℝ) ≤ max 1 ((εMax / εMin + 1) / 3) := le_max_left _ _
          have hsum_nn : 0 ≤ p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1) := by
            rw [← hsplit, hpw, hcast_last, hsucc_last]; exact le_of_lt hd_pos
          nlinarith
        · have hfy_ge : εMin ≤ ε G.eFY := (hεb G.eFY).1
          by_cases hR : εMax ≤ 2 * εMin
          · have hle1 : (1 : ℝ) ≤ max 1 ((εMax / εMin + 1) / 3) := le_max_left _ _
            have hsum_nn : 0 ≤ p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1) := by
              linarith [hCL_nn, hfy_ge, h2, hp2_ge]
            nlinarith
          · push Not at hR
            have hleR : (εMax / εMin + 1) / 3 ≤ max 1 ((εMax / εMin + 1) / 3) := le_max_right _ _
            have hsum_nn : 0 ≤ p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1) := by
              linarith [hCL_nn, hfy_ge, h2, hp2_ge]
            have hkey : (C_L + ε G.eFY + εMax) ≤
                ((εMax / εMin + 1) / 3) * (C_L + ε G.eFY + 2 * εMin) := by
              have hrew : ((εMax / εMin + 1) / 3) * (C_L + ε G.eFY + 2 * εMin) -
                  (C_L + ε G.eFY + εMax) =
                  ((εMax - 2 * εMin) * (C_L + ε G.eFY - εMin)) / (3 * εMin) := by
                field_simp; ring
              have hnum_nn : 0 ≤ (εMax - 2 * εMin) * (C_L + ε G.eFY - εMin) :=
                mul_nonneg (by linarith) (by linarith)
              have hdiv_nn : 0 ≤ ((εMax - 2 * εMin) * (C_L + ε G.eFY - εMin)) / (3 * εMin) :=
                div_nonneg hnum_nn (by linarith)
              linarith
            have h1 : ((εMax / εMin + 1) / 3) * (C_L + ε G.eFY + 2 * εMin) ≤
                ((εMax / εMin + 1) / 3) * (p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h2' : ((εMax / εMin + 1) / 3) *
                (p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1)) ≤
                max 1 ((εMax / εMin + 1) / 3) *
                (p1.weight (fun a => ε a.1.1) + p2.weight (fun a => ε a.1.1)) :=
              mul_le_mul_of_nonneg_right hleR hsum_nn
            linarith
    · -- Witness `prefixFinalWitnessGraph n hn3`
      let G := prefixFinalWitnessGraph n hn3
      have hconn : G.IsConnected := by
        have h0v : ∀ v : Fin (n + 1),
            UndirReachable (fun e : G.Edge => e.1.1) (fun e => e.1.2) Finset.univ 0 v := by
          intro v
          by_cases hv0 : v = 0
          · subst hv0; exact undirReachable_refl _ _ _ _
          · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv0 (Fin.ext h)
            have hmem : (0, v) ∈ G.edges := by
              simp only [G, prefixFinalWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_univ, true_and]
              right; refine ⟨⟨v.val - 1, by omega⟩, Prod.ext rfl (by ext; simp [Fin.succ]; omega)⟩
            exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, v), hmem⟩ : G.Edge))
        intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
      have hpq : IsPrefixQuarterGraph G := by
        intro e he
        simp only [G, prefixFinalWitnessGraph, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and] at he
        rcases he with rfl | ⟨k, rfl⟩
        · right; dsimp; omega
        · left; rfl
      have hmiss : ((⟨n - 1, by omega⟩ : Fin (n + 1)), Fin.last n) ∉ G.edges := by
        intro hmem
        simp only [G, prefixFinalWitnessGraph, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
      -- Witness weight function `ε1`: `prefixFinalWitnessEps` for `2 * εMin ≤ εMax`, else constant `εMin`.
      let eBad : G.Edge := ⟨(0, ⟨n - 1, by omega⟩), by
        simp only [G, prefixFinalWitnessGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and]
        right; refine ⟨⟨n - 2, by omega⟩, Prod.ext rfl (by ext; simp [Fin.succ]; omega)⟩⟩
      let ε : G.Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixFinalWitnessEps n hn3 εMin εMax else fun _e => εMin
      have heps_char : ∀ e : G.Edge,
          ε e = if 2 * εMin ≤ εMax then (if e = eBad then εMax else εMin) else εMin := by
        intro e
        dsimp only [ε]
        by_cases hR : 2 * εMin ≤ εMax
        · simp only [hR, ↓reduceIte, prefixFinalWitnessEps]
          have hiff : (e.1.1.val = 0 ∧ e.1.2.val = n - 1) ↔ e = eBad := by
            constructor
            · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
            · rintro rfl; simp [eBad]
          simp only [hiff]
        · simp only [hR, ↓reduceIte]
      have hεb : ∀ e : G.Edge, εMin ≤ ε e ∧ ε e ≤ εMax := by
        intro e; rw [heps_char e]; split_ifs <;> first | exact ⟨le_rfl, hε⟩ | exact ⟨hε, le_rfl⟩
      -- Compute `greedyPrefixErr G ε rlast = some (ε G.eFY + ε eBad)`
      have hcum : greedyCumAux G rlast.val (by omega) = some [eBad] := by
        have haux : ∀ k : ℕ, (hk : k + 1 ≤ n) → k + 1 = n - 1 →
            greedyCumAux G (k + 1) hk = some [eBad] := by
          intro k hk hkeq
          unfold greedyCumAux
          have hmem : ((0 : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
            have : ((0 : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) = eBad.1 :=
              Prod.ext rfl (by ext; simp [eBad]; omega)
            rw [this]; exact eBad.2
          simp only [hmem, ↓reduceDIte]
          congr 1; congr 1; exact Subtype.ext (Prod.ext rfl (by ext; simp [eBad]; omega))
        have heq1 : greedyCumAux G rlast.val (by omega) = greedyCumAux G ((n - 2) + 1) (by omega) := by
          congr 1; simp [rlast]; omega
        rw [heq1]
        exact haux (n - 2) (by omega) (by omega)
      have hfind : greedyFindPrefixFrom G rlast (n - rlast.val) rlast.val (by omega) = some [G.eFY] := by
        have hrem : n - rlast.val = 1 := by simp [rlast]; omega
        have htr : greedyTrailingAtomic G rlast rlast.val (by omega) = some [] :=
          greedyTrailingAtomic_self G rlast
        have hpref_fy : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
          have : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) = (0, Fin.last n) :=
            Prod.ext rfl (by ext; simp [rlast]; omega)
          rw [this]; exact G.mem_eFY
        have heq_f : ∀ (k : ℕ) (hs : rlast.val + k = n), k = 1 →
            greedyFindPrefixFrom G rlast k rlast.val hs = some [G.eFY] := by
          intro k hs hk1; subst hk1
          unfold greedyFindPrefixFrom
          simp only [hpref_fy, ↓reduceDIte, htr]
          congr 1; congr 1; exact Subtype.ext (Prod.ext rfl (by ext; simp [SpanGraph.eFY, rlast]; omega))
        exact heq_f (n - rlast.val) (by omega) hrem
      have herr_eq : greedyPrefixErr G ε rlast = some (ε G.eFY + ε eBad) := by
        unfold greedyPrefixErr greedyPrefixEdges
        rw [hcum, hfind]
        simp
      have hfy_ne_bad : G.eFY ≠ eBad := by
        intro h; have hv := congrArg (fun e : G.Edge => e.1.2.val) h
        simp [SpanGraph.eFY, eBad] at hv; omega
      refine ⟨hconn, hpq, hmiss, hεb, ε G.eFY + ε eBad, herr_eq, ?_⟩
      by_cases hR : 2 * εMin ≤ εMax
      · have hmax : max 1 ((εMax / εMin + 1) / 3) = (εMax / εMin + 1) / 3 := by
          apply max_eq_right
          have h1 : (2 : ℝ) ≤ εMax / εMin := (le_div_iff₀ hεMin).mpr (by linarith)
          linarith
        have hdist_eq : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) = 3 * εMin := by
          let e_atm : G.Edge := ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), by
            simp [G, prefixFinalWitnessGraph]⟩
          let e_p2 : G.Edge := ⟨(0, ⟨n - 2, by omega⟩), by
            simp only [G, prefixFinalWitnessGraph, Finset.mem_insert, Finset.mem_image,
              Finset.mem_univ, true_and]
            right; refine ⟨⟨n - 3, by omega⟩, Prod.ext rfl (by ext; simp [Fin.succ]; omega)⟩⟩
          have hne_atm : e_atm ≠ eBad := by
            intro h; have hv := congrArg (fun e : G.Edge => e.1.1.val) h
            simp [e_atm, eBad] at hv; omega
          have hne_p2 : e_p2 ≠ eBad := by
            intro h; have hv := congrArg (fun e : G.Edge => e.1.2.val) h
            simp [e_p2, eBad] at hv; omega
          have hle : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) ≤ 3 * εMin := by
            have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
            have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
              (fun e => le_trans (le_of_lt hεMin) (hεb e).1) Finset.univ
            let q : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                ⟨n - 1, by omega⟩ (Fin.last n) :=
              .cons (⟨e_atm, Finset.mem_univ _⟩, false) rfl rfl
                (.cons (⟨e_p2, Finset.mem_univ _⟩, false) rfl rfl
                  (.cons (⟨G.eFY, Finset.mem_univ _⟩, true) rfl rfl (.nil (Fin.last n))))
            have hq := (dirDist_attained _ _ _ hno (hconn _ _)).2 q
            have hw : q.weight (fun a => ε a.1.1) = 3 * εMin := by
              change ε e_atm + (ε e_p2 + (ε G.eFY + 0)) = 3 * εMin
              rw [heps_char e_atm, heps_char e_p2, heps_char G.eFY]
              simp [hR, hne_atm, hne_p2, hfy_ne_bad]; ring
            unfold undirDist undirDistOn; linarith
          have hge : 3 * εMin ≤ undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) := by
            obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) rlast.castSucc rlast.succ
            obtain ⟨p1, p2, hsplit⟩ := walk_split_at_zero (fun v : Fin (n + 1) => v.val ≤ rlast.val)
              (hzero_sep hpq rlast (by rwa [hcast_last, hsucc_last])) p (by simp) (by simp)
            have hp2_ge : εMin ≤ p2.weight (fun a => ε a.1.1) := by
              cases p2 with
              | cons a _ _ rest =>
                simp only [DirWalk.weight]
                have := (hεb a.1.1).1
                have := undirWalk_weight_nonneg _ (fun e => le_trans (le_of_lt hεMin) (hεb e.1).1) rest
                linarith
            obtain ⟨C_L, hCL_nn, _, hside⟩ :=
              prefixQuarter_left_side_bound hpq rlast (by simp [rlast]; omega)
                (by rwa [hcast_last, hsucc_last]) ε εMin εMax hεMin hεb [eBad] hcum p1
            rw [← hcast_last, ← hsucc_last, ← hpw, hsplit]
            rcases hside with h1 | h2
            · have heBad : ([eBad].map ε).sum = εMax := by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [heps_char eBad]; simp [hR]
              rw [heBad] at h1; linarith
            · linarith
          exact le_antisymm hle hge
        rw [hmax, hdist_eq, heps_char G.eFY, heps_char eBad]
        simp only [hR, ↓reduceIte, hfy_ne_bad]
        field_simp; ring
      · have hmax : max 1 ((εMax / εMin + 1) / 3) = 1 := by
          apply max_eq_left
          have h1 : εMax / εMin ≤ 2 := (div_le_iff₀ hεMin).mpr (by linarith)
          linarith
        have hdist_eq : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) = 2 * εMin := by
          have hle : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) ≤ 2 * εMin := by
            have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
            have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
              (fun e => le_trans (le_of_lt hεMin) (hεb e).1) Finset.univ
            let q : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                ⟨n - 1, by omega⟩ (Fin.last n) :=
              .cons (⟨eBad, Finset.mem_univ _⟩, false) rfl rfl
                (.cons (⟨G.eFY, Finset.mem_univ _⟩, true) rfl rfl (.nil (Fin.last n)))
            have hq := (dirDist_attained _ _ _ hno (hconn _ _)).2 q
            have hw : q.weight (fun a => ε a.1.1) = 2 * εMin := by
              change ε eBad + (ε G.eFY + 0) = 2 * εMin
              rw [heps_char eBad, heps_char G.eFY]; simp [hR]; ring
            unfold undirDist undirDistOn; linarith
          have hge : 2 * εMin ≤ undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) := by
            obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) ⟨n - 1, by omega⟩ (Fin.last n)
            have hlen := walk_length_ge_two_of_nonadj
              (by intro h; have := congrArg Fin.val h; simp at this; omega)
              hmiss (fun h => by have := G.src_lt_dst _ h; simp [Fin.lt_def] at this; omega) p
            have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hεb e).1)
              ∅ p (fun _ h => absurd h (Finset.notMem_empty _)) 2
              (by simpa using hlen)
            rw [Finset.sum_empty, zero_add] at hwt
            rw [← hpw]; norm_num at hwt; linarith
          exact le_antisymm hle hge
        rw [hmax, hdist_eq, heps_char G.eFY, heps_char eBad]
        simp only [hR, ↓reduceIte]
        field_simp; ring
  -- PART 2: Arbitrary missing period on prefix-plus-quarter graphs (`n ≥ 4`)
  have hpart2 : ∀ hn4 : 4 ≤ n,
      let r2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hn4⟩
      let ε2 : (prefixMidWitnessGraph n hn4).Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixMidWitnessEps n hn4 εMin εMax else fun _e => εMin
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected) (hpq : IsPrefixQuarterGraph G)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε r = some err →
        err / undirDist G ε r.castSucc r.succ ≤ max 1 ((εMax / εMin) / 2)) ∧
      ((prefixMidWitnessGraph n hn4).IsConnected ∧
        IsPrefixQuarterGraph (prefixMidWitnessGraph n hn4) ∧
        (r2.castSucc, r2.succ) ∉ (prefixMidWitnessGraph n hn4).edges ∧
        (∀ e, εMin ≤ ε2 e ∧ ε2 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (prefixMidWitnessGraph n hn4) ε2 r2 = some err ∧
          err / undirDist (prefixMidWitnessGraph n hn4) ε2 r2.castSucc r2.succ =
            max 1 ((εMax / εMin) / 2)) := by
    intro hn4
    have hside_ratio : ∀ (a b C : ℝ), 0 ≤ C → a ≤ C + εMax → (a ≤ b ∨ C + 2 * εMin ≤ b) →
        0 ≤ b → a ≤ max 1 ((εMax / εMin) / 2) * b := by
      intro a b C hC ha hab hb
      have hge1 : (1 : ℝ) ≤ max 1 ((εMax / εMin) / 2) := le_max_left _ _
      have hgeR : (εMax / εMin) / 2 ≤ max 1 ((εMax / εMin) / 2) := le_max_right _ _
      rcases hab with h1 | h2
      · nlinarith
      · by_cases hR : εMax ≤ 2 * εMin
        · nlinarith
        · push Not at hR
          have hR1 : (1 : ℝ) ≤ (εMax / εMin) / 2 := by
            have : (2 : ℝ) ≤ εMax / εMin := (le_div_iff₀ hεMin).mpr (by linarith)
            linarith
          have hkey : C + εMax ≤ ((εMax / εMin) / 2) * (C + 2 * εMin) := by
            have hrew : ((εMax / εMin) / 2) * (C + 2 * εMin) =
                ((εMax / εMin) / 2) * C + εMax := by field_simp
            rw [hrew]; nlinarith
          have h1 : ((εMax / εMin) / 2) * (C + 2 * εMin) ≤ ((εMax / εMin) / 2) * b :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h2' : ((εMax / εMin) / 2) * b ≤ max 1 ((εMax / εMin) / 2) * b :=
            mul_le_mul_of_nonneg_right hgeR hb
          linarith
    constructor
    · intro r G hconn hpq hmiss ε hεb err herr
      unfold greedyPrefixErr greedyPrefixEdges at herr
      cases hcum : greedyCumAux G r.val (by omega) with
      | none => rw [hcum] at herr; simp at herr
      | some prior =>
        rw [hcum] at herr
        cases hfind : greedyFindPrefixFrom G r (n - r.val) r.val (by omega) with
        | none => rw [hfind] at herr; simp at herr
        | some suffix =>
          rw [hfind] at herr
          cases suffix with
          | nil => simp at herr
          | cons pref after =>
            simp only [Option.map_some, Option.some.injEq, List.map_cons, List.sum_cons,
              List.map_append, List.sum_append] at herr
            obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) r.castSucc r.succ
            obtain ⟨p1, p2, hsplit⟩ := walk_split_at_zero (fun v : Fin (n + 1) => v.val ≤ r.val)
              (hzero_sep hpq r hmiss) p (by simp) (by simp)
            have hp1_nn : 0 ≤ p1.weight (fun a => ε a.1.1) :=
              undirWalk_weight_nonneg _ (fun e => le_trans (le_of_lt hεMin) (hεb e.1).1) p1
            have hp2_nn : 0 ≤ p2.weight (fun a => ε a.1.1) :=
              undirWalk_weight_nonneg _ (fun e => le_trans (le_of_lt hεMin) (hεb e.1).1) p2
            have hL_bound : (prior.map ε).sum ≤
                max 1 ((εMax / εMin) / 2) * p1.weight (fun a => ε a.1.1) := by
              by_cases hr0 : r.val = 0
              · have hcum0 : ∀ (k : ℕ) (hk : k ≤ n), k = 0 → greedyCumAux G k hk = some [] := by
                  intro k hk h; subst h; rfl
                have h0 := hcum0 r.val (by omega) hr0
                rw [h0] at hcum
                have hp_nil : prior = [] := (Option.some.inj hcum).symm
                rw [hp_nil]; simp only [List.map_nil, List.sum_nil]
                exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hp1_nn
              · obtain ⟨C_L, hCL_nn, herrL_le, hsideL⟩ :=
                  prefixQuarter_left_side_bound hpq r (by omega) hmiss ε εMin εMax hεMin hεb prior hcum p1
                exact hside_ratio _ _ C_L hCL_nn herrL_le hsideL hp1_nn
            obtain ⟨C_R, hCR_nn, herrR_le, hsideR⟩ :=
              prefixQuarter_right_side_bound hpq r hmiss ε εMin εMax hεMin hεb pref after hfind p2
            have hR_bound : ((pref :: after).map ε).sum ≤
                max 1 ((εMax / εMin) / 2) * p2.weight (fun a => ε a.1.1) :=
              hside_ratio _ _ C_R hCR_nn herrR_le hsideR hp2_nn
            have hd_pos : 0 < undirDist G ε r.castSucc r.succ :=
              undirDistOn_pos (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
                (fun e => lt_of_lt_of_le hεMin (hεb e).1) Finset.univ (hconn r.castSucc r.succ)
                (by intro h; have := congrArg Fin.val h; simp at this)
            rw [div_le_iff₀ hd_pos, ← hpw, hsplit, ← herr]
            simp only [List.map_cons, List.sum_cons] at hR_bound
            linarith
    · -- Witness `prefixMidWitnessGraph n hn4` at `r = 2`
      let G := prefixMidWitnessGraph n hn4
      let r2 : Fin n := ⟨2, by omega⟩
      have hconn : G.IsConnected := by
        have h0v : ∀ v : Fin (n + 1),
            UndirReachable (fun e : G.Edge => e.1.1) (fun e => e.1.2) Finset.univ 0 v := by
          intro v
          by_cases hv0 : v = 0
          · subst hv0; exact undirReachable_refl _ _ _ _
          · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv0 (Fin.ext h)
            have hmem : (0, v) ∈ G.edges := by
              simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_univ, true_and]
              right; right; refine ⟨⟨v.val - 1, by omega⟩, Prod.ext rfl (by ext; simp [Fin.succ]; omega)⟩
            exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, v), hmem⟩ : G.Edge))
        intro u v; exact undirReachable_trans (undirReachable_symm (h0v u)) (h0v v)
      have hpq : IsPrefixQuarterGraph G := by
        intro e he
        simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and] at he
        rcases he with rfl | rfl | ⟨k, rfl⟩
        · right; rfl
        · right; rfl
        · left; rfl
      have hmiss : (r2.castSucc, r2.succ) ∉ G.edges := by
        intro hmem
        simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
          Fin.val_castSucc, Fin.val_succ, r2] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
      let e02 : G.Edge := ⟨(0, ⟨2, by omega⟩), by
        simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and]
        right; right; exact ⟨⟨1, by omega⟩, by apply Prod.ext rfl; ext; rfl⟩⟩
      let e03 : G.Edge := ⟨(0, ⟨3, by omega⟩), by
        simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and]
        right; right; exact ⟨⟨2, by omega⟩, by apply Prod.ext rfl; ext; rfl⟩⟩
      let ε : G.Edge → ℝ :=
        if 2 * εMin ≤ εMax then prefixMidWitnessEps n hn4 εMin εMax else fun _e => εMin
      have heps_char : ∀ e : G.Edge,
          ε e = if 2 * εMin ≤ εMax then (if e = e02 ∨ e = e03 then εMax else εMin) else εMin := by
        intro e
        dsimp only [ε]
        by_cases hR : 2 * εMin ≤ εMax
        · simp only [hR, ↓reduceIte, prefixMidWitnessEps]
          have hiff : (e.1.1.val = 0 ∧ (e.1.2.val = 2 ∨ e.1.2.val = 3)) ↔ (e = e02 ∨ e = e03) := by
            constructor
            · rintro ⟨h1, h2 | h3⟩
              · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
              · exact Or.inr (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h3)))
            · rintro (rfl | rfl) <;> simp [e02, e03]
          simp only [hiff]
        · simp only [hR, ↓reduceIte]
      have hεb : ∀ e : G.Edge, εMin ≤ ε e ∧ ε e ≤ εMax := by
        intro e; rw [heps_char e]; split_ifs <;> first | exact ⟨le_rfl, hε⟩ | exact ⟨hε, le_rfl⟩
      have hcum : greedyCumAux G r2.val (by omega) = some [e02] := by
        change greedyCumAux G 2 (by omega) = some [e02]
        unfold greedyCumAux
        have hmem : ((0 : Fin (n + 1)), (⟨2, by omega⟩ : Fin (n + 1))) ∈ G.edges := e02.2
        simp only [hmem, ↓reduceDIte]
        rfl
      have hfind : greedyFindPrefixFrom G r2 (n - r2.val) r2.val (by omega) = some [e03] := by
        have hrem : ∃ m, n - r2.val = m + 1 := ⟨n - 3, by simp [r2]; omega⟩
        obtain ⟨m, hm⟩ := hrem
        have haux : ∀ k : ℕ, (hs : r2.val + k = n) → k = m + 1 →
            greedyFindPrefixFrom G r2 k r2.val hs = some [e03] := by
          intro k hs hk; subst hk
          unfold greedyFindPrefixFrom
          have hmem : ((0 : Fin (n + 1)), (⟨r2.val + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := e03.2
          have htr : greedyTrailingAtomic G r2 r2.val (by omega) = some [] := by
            change greedyTrailingAtomic G r2 2 (by omega) = some []
            unfold greedyTrailingAtomic
            simp [r2]
          simp only [hmem, ↓reduceDIte, htr]
          rfl
        exact haux (n - r2.val) (by omega) hm
      have herr_eq : greedyPrefixErr G ε r2 = some (ε e03 + ε e02) := by
        unfold greedyPrefixErr greedyPrefixEdges
        rw [hcum, hfind]
        simp
      refine ⟨hconn, hpq, hmiss, hεb, ε e03 + ε e02, herr_eq, ?_⟩
      by_cases hR : 2 * εMin ≤ εMax
      · have hmax : max 1 ((εMax / εMin) / 2) = (εMax / εMin) / 2 := by
          apply max_eq_right
          have h1 : (2 : ℝ) ≤ εMax / εMin := (le_div_iff₀ hεMin).mpr (by linarith)
          linarith
        have hdist_eq : undirDist G ε r2.castSucc r2.succ = 4 * εMin := by
          let e12 : G.Edge := ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [G, prefixMidWitnessGraph]⟩
          let e01 : G.Edge := ⟨(0, ⟨1, by omega⟩), by
            simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and]
            right; right; exact ⟨⟨0, by omega⟩, by apply Prod.ext rfl; ext; rfl⟩⟩
          let e04 : G.Edge := ⟨(0, ⟨4, by omega⟩), by
            simp only [G, prefixMidWitnessGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and]
            right; right; exact ⟨⟨3, by omega⟩, by apply Prod.ext rfl; ext; rfl⟩⟩
          let e34 : G.Edge := ⟨(⟨3, by omega⟩, ⟨4, by omega⟩), by simp [G, prefixMidWitnessGraph]⟩
          have hne_good : ∀ e ∈ ({e12, e01, e04, e34} : Finset G.Edge), ¬ (e = e02 ∨ e = e03) := by
            intro e he hbad
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl <;> rcases hbad with h | h <;>
              (have hv := congrArg (fun x : G.Edge => (x.1.1.val, x.1.2.val)) h;
               simp [e12, e01, e04, e34, e02, e03] at hv)
          have hle : undirDist G ε r2.castSucc r2.succ ≤ 4 * εMin := by
            have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
            have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
              (fun e => le_trans (le_of_lt hεMin) (hεb e).1) Finset.univ
            let q : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                r2.castSucc r2.succ :=
              .cons (⟨e12, Finset.mem_univ _⟩, false) rfl rfl
                (.cons (⟨e01, Finset.mem_univ _⟩, false) rfl rfl
                  (.cons (⟨e04, Finset.mem_univ _⟩, true) rfl rfl
                    (.cons (⟨e34, Finset.mem_univ _⟩, false) rfl rfl (.nil r2.succ))))
            have hq := (dirDist_attained _ _ _ hno (hconn _ _)).2 q
            have hw : q.weight (fun a => ε a.1.1) = 4 * εMin := by
              have h1 := hne_good e12 (by simp)
              have h2 := hne_good e01 (by simp)
              have h3 := hne_good e04 (by simp)
              have h4 := hne_good e34 (by simp)
              change ε e12 + (ε e01 + (ε e04 + (ε e34 + 0))) = 4 * εMin
              rw [heps_char e12, heps_char e01, heps_char e04, heps_char e34]
              simp [hR, h1, h2, h3, h4]; ring
            unfold undirDist undirDistOn; linarith
          have hge : 4 * εMin ≤ undirDist G ε r2.castSucc r2.succ := by
            obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) r2.castSucc r2.succ
            obtain ⟨p1, p2, hsplit⟩ := walk_split_at_zero (fun v : Fin (n + 1) => v.val ≤ r2.val)
              (hzero_sep hpq r2 hmiss) p (by simp) (by simp)
            obtain ⟨C_L, hCL_nn, _, hsideL⟩ :=
              prefixQuarter_left_side_bound hpq r2 (by simp [r2]) hmiss ε εMin εMax hεMin hεb [e02] hcum p1
            obtain ⟨C_R, hCR_nn, _, hsideR⟩ :=
              prefixQuarter_right_side_bound hpq r2 hmiss ε εMin εMax hεMin hεb e03 [] hfind p2
            have hp1_ge : 2 * εMin ≤ p1.weight (fun a => ε a.1.1) := by
              rcases hsideL with h1 | h2
              · have he02 : ([e02].map ε).sum = εMax := by
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  rw [heps_char e02]; simp [hR]
                rw [he02] at h1; linarith
              · linarith
            have hp2_ge : 2 * εMin ≤ p2.weight (fun a => ε a.1.1) := by
              rcases hsideR with h1 | h2
              · have he03 : ([e03].map ε).sum = εMax := by
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  rw [heps_char e03]; simp [hR]
                rw [he03] at h1; linarith
              · linarith
            rw [← hpw, hsplit]; linarith
          exact le_antisymm hle hge
        rw [hmax, hdist_eq, heps_char e03, heps_char e02]
        simp only [hR, ↓reduceIte, or_true, true_or]
        field_simp; ring
      · have hmax : max 1 ((εMax / εMin) / 2) = 1 := by
          apply max_eq_left
          have h1 : εMax / εMin ≤ 2 := (div_le_iff₀ hεMin).mpr (by linarith)
          linarith
        have hdist_eq : undirDist G ε r2.castSucc r2.succ = 2 * εMin := by
          have hle : undirDist G ε r2.castSucc r2.succ ≤ 2 * εMin := by
            have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
            have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
              (fun e => le_trans (le_of_lt hεMin) (hεb e).1) Finset.univ
            let q : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
                r2.castSucc r2.succ :=
              .cons (⟨e02, Finset.mem_univ _⟩, false) rfl rfl
                (.cons (⟨e03, Finset.mem_univ _⟩, true) rfl rfl (.nil r2.succ))
            have hq := (dirDist_attained _ _ _ hno (hconn _ _)).2 q
            have hw : q.weight (fun a => ε a.1.1) = 2 * εMin := by
              change ε e02 + (ε e03 + 0) = 2 * εMin
              rw [heps_char e02, heps_char e03]; simp [hR]; ring
            unfold undirDist undirDistOn; linarith
          have hge : 2 * εMin ≤ undirDist G ε r2.castSucc r2.succ := by
            obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) r2.castSucc r2.succ
            have hlen := walk_length_ge_two_of_nonadj
              (by intro h; have := congrArg Fin.val h; simp at this)
              hmiss (fun h => by have := G.src_lt_dst _ h; simp [Fin.lt_def] at this) p
            have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hεb e).1)
              ∅ p (fun _ h => absurd h (Finset.notMem_empty _)) 2 (by simpa using hlen)
            rw [Finset.sum_empty, zero_add] at hwt
            rw [← hpw]; norm_num at hwt; linarith
          exact le_antisymm hle hge
        rw [hmax, hdist_eq, heps_char e03, heps_char e02]
        simp only [hR, ↓reduceIte]
        field_simp; ring
  -- PART 3a: Incompleteness on `suffixStarGraph n` (`n ≥ 3`)
  have hpart3a : ∀ hn3 : 3 ≤ n,
      (suffixStarGraph n (by omega)).IsConnected ∧
      ∀ r : Fin n, r.val + 1 < n →
        (r.castSucc, r.succ) ∉ (suffixStarGraph n (by omega)).edges ∧
        (∃ α : (suffixStarGraph n (by omega)).Edge → ℝ,
          IsUnbiased (suffixStarGraph n (by omega)) r α ∧
          ∀ e : (suffixStarGraph n (by omega)).Edge,
            α e = (if e.1 = (r.castSucc, Fin.last n) then (1 : ℝ) else 0) -
                  (if e.1 = (r.succ, Fin.last n) then 1 else 0)) ∧
        greedyPrefixEdges (suffixStarGraph n (by omega)) r = none := by
    intro hn3
    let G := suffixStarGraph n (by omega)
    have hconn : G.IsConnected := by
      have hvn : ∀ v : Fin (n + 1),
          UndirReachable (fun e : G.Edge => e.1.1) (fun e => e.1.2) Finset.univ v (Fin.last n) := by
        intro v
        by_cases hvn : v = Fin.last n
        · subst hvn; exact undirReachable_refl _ _ _ _
        · have hvlt : v.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt)
            (fun h => hvn (Fin.ext h))
          have hmem : (v, Fin.last n) ∈ G.edges := by
            simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨⟨v.val, hvlt⟩, by apply Prod.ext <;> ext <;> rfl⟩
          exact undirReachable_edge _ _ (Finset.mem_univ (⟨(v, Fin.last n), hmem⟩ : G.Edge))
      intro u v; exact undirReachable_trans (hvn u) (undirReachable_symm (hvn v))
    refine ⟨hconn, fun r hr => ?_⟩
    have hmiss : (r.castSucc, r.succ) ∉ G.edges := by
      intro hmem
      simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_succ, Fin.val_last] at hmem
      rcases hmem with ⟨_, _, h2⟩; omega
    have hunb : ∃ α : G.Edge → ℝ, IsUnbiased G r α ∧
        ∀ e : G.Edge, α e = (if e.1 = (r.castSucc, Fin.last n) then (1 : ℝ) else 0) -
              (if e.1 = (r.succ, Fin.last n) then 1 else 0) := by
      let e1 : G.Edge := ⟨(r.castSucc, Fin.last n), by
        simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨r, rfl⟩⟩
      let e2 : G.Edge := ⟨(r.succ, Fin.last n), by
        simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨r.val + 1, hr⟩, by apply Prod.ext <;> ext <;> rfl⟩⟩
      let α : G.Edge → ℝ := fun e =>
        (if e.1 = (r.castSucc, Fin.last n) then (1 : ℝ) else 0) -
        (if e.1 = (r.succ, Fin.last n) then 1 else 0)
      refine ⟨α, fun q => ?_, fun _ => rfl⟩
      unfold linEst
      have hsplit : (∑ e : G.Edge, α e * spanVal q e.1) =
          (∑ e : G.Edge, (if e = e1 then (1 : ℝ) else 0) * spanVal q e.1) -
          (∑ e : G.Edge, (if e = e2 then (1 : ℝ) else 0) * spanVal q e.1) := by
        rw [← Finset.sum_sub_distrib]
        congr 1; ext e
        have h1 : (e.1 = (r.castSucc, Fin.last n)) ↔ e = e1 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        have h2 : (e.1 = (r.succ, Fin.last n)) ↔ e = e2 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp only [α, h1, h2]; ring
      rw [hsplit]
      have hs1 : (∑ e : G.Edge, (if e = e1 then (1 : ℝ) else 0) * spanVal q e.1) = spanVal q e1.1 := by
        rw [Finset.sum_eq_single e1]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ e1) h
      have hs2 : (∑ e : G.Edge, (if e = e2 then (1 : ℝ) else 0) * spanVal q e.1) = spanVal q e2.1 := by
        rw [Finset.sum_eq_single e2]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ e2) h
      rw [hs1, hs2]
      unfold spanVal
      have := cumPotential_succ q r
      dsimp [e1, e2]
      linarith
    have hnone : greedyPrefixEdges G r = none := by
      by_cases hr0 : r.val = 0
      · -- `r = 0`: `greedyFindPrefixFrom` fails because every prefix has `l = n - 1` and `(n - 2, n - 1) ∉ G`
        unfold greedyPrefixEdges
        cases hcum : greedyCumAux G r.val (by omega) with
        | none => rfl
        | some prior =>
          cases hfind : greedyFindPrefixFrom G r (n - r.val) r.val (by omega) with
          | none => rfl
          | some S =>
            exfalso
            obtain ⟨l, hl, _, hlpref, after, _, hafter, _⟩ :=
              greedyFindPrefixFrom_spec G r (n - r.val) r.val (by omega) le_rfl S hfind
            simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and,
              Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at hlpref
            rcases hlpref with ⟨_, _, hl_eq⟩
            obtain ⟨hatoms, _⟩ := greedyTrailingAtomic_spec G r l hl after hafter
            have hmem := hatoms (n - 2) (by omega) (by omega)
            simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and,
              Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at hmem
            rcases hmem with ⟨_, _, hbad⟩; omega
      · -- `r.val ≥ 1`: `greedyCumAux` fails immediately since `(0, r) ∉ G` and `(r - 1, r) ∉ G`!
        unfold greedyPrefixEdges
        cases hcum : greedyCumAux G r.val (by omega) with
        | none => rfl
        | some prior =>
          exfalso
          obtain ⟨j, hj1, hjr, hjpref, _, _, _⟩ :=
            greedyCumAux_spec G r.val (by omega) (by omega) prior hcum
          simp only [G, suffixStarGraph, Finset.mem_image, Finset.mem_univ, true_and,
            Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at hjpref
          rcases hjpref with ⟨_, _, hj_eq⟩; omega
    exact ⟨hmiss, hunb, hnone⟩
  -- PART 3b: General simple span graphs (`n ≥ 4`), exact `(n / 2) * R`
  have hpart3b : ∀ hn4 : 4 ≤ n,
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one⟩
      let vLast : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn4) Nat.zero_lt_one)⟩
      let ε3 : (generalPrefixWitnessGraph n hn4).Edge → ℝ :=
        generalPrefixWitnessEps n hn4 εMin εMax
      (∀ (r : Fin n) (G : SpanGraph n) (hG : G.IsConnected)
        (hmiss : (r.castSucc, r.succ) ∉ G.edges)
        (ε : G.Edge → ℝ) (hεb : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax) (err : ℝ),
        greedyPrefixErr G ε r = some err →
        err / undirDist G ε r.castSucc r.succ ≤ ((n : ℝ) / 2) * (εMax / εMin)) ∧
      ((generalPrefixWitnessGraph n hn4).IsConnected ∧
        (vLast, Fin.last n) ∉ (generalPrefixWitnessGraph n hn4).edges ∧
        (∀ e, εMin ≤ ε3 e ∧ ε3 e ≤ εMax) ∧
        ∃ err : ℝ,
          greedyPrefixErr (generalPrefixWitnessGraph n hn4) ε3 rLast = some err ∧
          err / undirDist (generalPrefixWitnessGraph n hn4) ε3 vLast (Fin.last n) =
            ((n : ℝ) / 2) * (εMax / εMin)) := by
    intro hn4
    constructor
    · intro r G hconn hmiss ε hεb err herr
      unfold greedyPrefixErr greedyPrefixEdges at herr
      cases hcum : greedyCumAux G r.val (by omega) with
      | none => rw [hcum] at herr; simp at herr
      | some prior =>
        rw [hcum] at herr
        cases hfind : greedyFindPrefixFrom G r (n - r.val) r.val (by omega) with
        | none => rw [hfind] at herr; simp at herr
        | some suffix =>
          rw [hfind] at herr
          cases suffix with
          | nil => simp at herr
          | cons pref after =>
            simp only [Option.map_some, Option.some.injEq] at herr
            have hlen_prior := greedyCumAux_length_le G r.val (by omega) prior hcum
            obtain ⟨l, hl, _, _, after', hSeq, hafter, _⟩ :=
              greedyFindPrefixFrom_spec G r (n - r.val) r.val (by omega) le_rfl (pref :: after) hfind
            simp only [List.cons.injEq] at hSeq
            rcases hSeq with ⟨_, rfl⟩
            have hlen_after := greedyTrailingAtomic_length_le G r l hl after hafter
            have hlen_tot : (pref :: (prior ++ after)).length ≤ n := by
              simp only [List.length_cons, List.length_append]; omega
            have herr_le : err ≤ (n : ℝ) * εMax := by
              rw [← herr]
              have h1 := list_map_sum_le ε εMax (fun e => (hεb e).2) (pref :: (prior ++ after))
              have hlenR : ((pref :: (prior ++ after)).length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_tot
              exact h1.trans (mul_le_mul_of_nonneg_right hlenR (le_of_lt hεMax_pos))
            have hdist_ge : 2 * εMin ≤ undirDist G ε r.castSucc r.succ := by
              obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) r.castSucc r.succ
              have hlen := walk_length_ge_two_of_nonadj
                (by intro h; have := congrArg Fin.val h; simp at this)
                hmiss (fun h => by have := G.src_lt_dst _ h; simp [Fin.lt_def] at this) p
              have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hεb e).1)
                ∅ p (fun _ h => absurd h (Finset.notMem_empty _)) 2 (by simpa using hlen)
              rw [Finset.sum_empty, zero_add] at hwt
              rw [← hpw]; norm_num at hwt; linarith
            have hd_pos : 0 < undirDist G ε r.castSucc r.succ := by linarith
            calc err / undirDist G ε r.castSucc r.succ
                ≤ ((n : ℝ) * εMax) / (2 * εMin) := by
                  rw [div_le_div_iff₀ hd_pos (by linarith)]
                  have hnn : 0 ≤ (n : ℝ) * εMax := by positivity
                  nlinarith
              _ = ((n : ℝ) / 2) * (εMax / εMin) := by ring
    · -- Witness `generalPrefixWitnessGraph n hn4` at `r = n - 1`
      let G := generalPrefixWitnessGraph n hn4
      let rlast : Fin n := ⟨n - 1, by omega⟩
      have hconn : G.IsConnected := by
        have h0v : ∀ k : ℕ, (hk : k ≤ n - 1) →
            UndirReachable (fun e : G.Edge => e.1.1) (fun e => e.1.2) Finset.univ 0 ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; exact undirReachable_refl _ _ _ 0
          | succ m ih =>
            intro hm
            have hmem : ((⟨m, by omega⟩ : Fin (n + 1)), (⟨m + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
              simp only [G, generalPrefixWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ, true_and]
              right; right; right
              exact ⟨⟨m, by omega⟩, by dsimp; omega, by apply Prod.ext <;> ext <;> rfl⟩
            exact undirReachable_trans (ih (by omega))
              (undirReachable_edge _ _ (Finset.mem_univ (⟨_, hmem⟩ : G.Edge)))
        have h0all : ∀ v : Fin (n + 1),
            UndirReachable (fun e : G.Edge => e.1.1) (fun e => e.1.2) Finset.univ 0 v := by
          intro v
          by_cases hvn : v = Fin.last n
          · subst hvn; exact undirReachable_edge _ _ (Finset.mem_univ G.eFY)
          · have hvlt : v.val ≤ n - 1 := by
              have := Nat.le_of_lt_succ v.isLt
              have hne : v.val ≠ n := fun h => hvn (Fin.ext h)
              omega
            exact h0v v.val hvlt
        intro u v; exact undirReachable_trans (undirReachable_symm (h0all u)) (h0all v)
      have hmiss : ((⟨n - 1, by omega⟩ : Fin (n + 1)), Fin.last n) ∉ G.edges := by
        intro hmem
        simp only [G, generalPrefixWitnessGraph, Finset.mem_insert, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
          Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨r, hr, _, h2⟩ <;> omega
      let eShort1 : G.Edge := ⟨(⟨1, by omega⟩, ⟨n - 1, by omega⟩), by
        simp [G, generalPrefixWitnessGraph]⟩
      let eShort2 : G.Edge := ⟨(⟨1, by omega⟩, Fin.last n), by
        simp [G, generalPrefixWitnessGraph]⟩
      let ε : G.Edge → ℝ := generalPrefixWitnessEps n hn4 εMin εMax
      have heps_char : ∀ e : G.Edge, ε e = if e = eShort1 ∨ e = eShort2 then εMin else εMax := by
        intro e
        dsimp only [ε, generalPrefixWitnessEps]
        have hiff : (e.1.1.val = 1 ∧ (e.1.2.val = n - 1 ∨ e.1.2.val = n)) ↔ (e = eShort1 ∨ e = eShort2) := by
          constructor
          · rintro ⟨h1, h2 | h3⟩
            · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
            · exact Or.inr (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h3)))
          · rintro (rfl | rfl) <;> simp [eShort1, eShort2]
        simp only [hiff]
      have hεb : ∀ e : G.Edge, εMin ≤ ε e ∧ ε e ≤ εMax := by
        intro e; rw [heps_char e]; split_ifs <;> first | exact ⟨le_rfl, hε⟩ | exact ⟨hε, le_rfl⟩
      -- Prove `greedyCumAux G m` for `1 ≤ m ≤ n - 1` returns all `m` atomic edges `(0,1), ..., (m-1,m)`,
      -- each with weight `εMax` (since `eShort1, eShort2` have `src = 1` and `dst ≥ 3 > 2`).
      have hcum_all : ∀ (m : ℕ) (hm : m ≤ n - 1) (hm1 : 1 ≤ m),
          ∃ L, greedyCumAux G m (by omega) = some L ∧ (L.map ε).sum = (m : ℝ) * εMax := by
        intro m
        induction m with
        | zero => intro _ hm1; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            have h01 : ((0 : Fin (n + 1)), (⟨1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
              simp only [G, generalPrefixWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ, true_and]
              right; right; right
              exact ⟨⟨0, by omega⟩, by dsimp; omega, by apply Prod.ext <;> ext <;> rfl⟩
            refine ⟨[⟨(0, ⟨1, by omega⟩), h01⟩], ?_, ?_⟩
            · unfold greedyCumAux; simp only [h01, ↓reduceDIte]
            · have hne1 : (⟨(0, ⟨1, by omega⟩), h01⟩ : G.Edge) ≠ eShort1 := by
                intro h; have := congrArg (fun e : G.Edge => e.1.1.val) h; simp [eShort1] at this
              have hne2 : (⟨(0, ⟨1, by omega⟩), h01⟩ : G.Edge) ≠ eShort2 := by
                intro h; have := congrArg (fun e : G.Edge => e.1.1.val) h; simp [eShort2] at this
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [heps_char]; simp [hne1, hne2]
          · have hno0 : ((0 : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∉ G.edges := by
              intro hmem
              simp only [G, generalPrefixWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff,
                Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hmem
              rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨r, _, h1, h2⟩ <;> omega
            have hatom : ((⟨k, by omega⟩ : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
              simp only [G, generalPrefixWitnessGraph, Finset.mem_insert, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ, true_and]
              right; right; right
              exact ⟨⟨k, by omega⟩, by dsimp; omega, by apply Prod.ext <;> ext <;> rfl⟩
            obtain ⟨prior, hprior, hpsum⟩ := ih (by omega) (by omega)
            refine ⟨prior ++ [⟨(⟨k, by omega⟩, ⟨k + 1, by omega⟩), hatom⟩], ?_, ?_⟩
            · unfold greedyCumAux
              simp only [hno0, ↓reduceDIte, show 0 < k by omega, hatom, hprior, ↓reduceIte]
            · have hne1 : (⟨(⟨k, by omega⟩, ⟨k + 1, by omega⟩), hatom⟩ : G.Edge) ≠ eShort1 := by
                intro h; have hv := congrArg (fun e : G.Edge => (e.1.1.val, e.1.2.val)) h
                simp [eShort1] at hv; omega
              have hne2 : (⟨(⟨k, by omega⟩, ⟨k + 1, by omega⟩), hatom⟩ : G.Edge) ≠ eShort2 := by
                intro h; have hv := congrArg (fun e : G.Edge => (e.1.1.val, e.1.2.val)) h
                simp [eShort2] at hv; omega
              rw [List.map_append, List.sum_append, hpsum]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [heps_char]
              simp only [hne1, hne2, or_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
              ring
      obtain ⟨prior, hcum, hpsum⟩ := hcum_all (n - 1) le_rfl (by omega)
      have hfind : greedyFindPrefixFrom G rlast (n - rlast.val) rlast.val (by omega) = some [G.eFY] := by
        have hrem : n - rlast.val = 1 := by simp [rlast]; omega
        have htr : greedyTrailingAtomic G rlast rlast.val (by omega) = some [] :=
          greedyTrailingAtomic_self G rlast
        have hpref_fy : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
          have : ((0 : Fin (n + 1)), (⟨rlast.val + 1, by omega⟩ : Fin (n + 1))) = (0, Fin.last n) :=
            Prod.ext rfl (by ext; simp [rlast]; omega)
          rw [this]; exact G.mem_eFY
        have heq_f : ∀ (k : ℕ) (hs : rlast.val + k = n), k = 1 →
            greedyFindPrefixFrom G rlast k rlast.val hs = some [G.eFY] := by
          intro k hs hk1; subst hk1
          unfold greedyFindPrefixFrom
          simp only [hpref_fy, ↓reduceDIte, htr]
          congr 1; congr 1; exact Subtype.ext (Prod.ext rfl (by ext; simp [SpanGraph.eFY, rlast]; omega))
        exact heq_f (n - rlast.val) (by omega) hrem
      have hfy_ne1 : G.eFY ≠ eShort1 := by
        intro h; have := congrArg (fun e : G.Edge => e.1.1.val) h; simp [SpanGraph.eFY, eShort1] at this
      have hfy_ne2 : G.eFY ≠ eShort2 := by
        intro h; have := congrArg (fun e : G.Edge => e.1.1.val) h; simp [SpanGraph.eFY, eShort2] at this
      have herr_eq : greedyPrefixErr G ε rlast = some ((n : ℝ) * εMax) := by
        unfold greedyPrefixErr greedyPrefixEdges
        have hcum' : greedyCumAux G rlast.val (by omega) = some prior := hcum
        rw [hcum', hfind]
        simp only [Option.map_some, Option.some.injEq, List.map_cons, List.sum_cons,
          List.append_nil, hpsum]
        rw [heps_char G.eFY]
        simp only [hfy_ne1, hfy_ne2, or_self, ↓reduceIte,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have hdist_eq : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) = 2 * εMin := by
        have hle : undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) ≤ 2 * εMin := by
          have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
          have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2) ε
            (fun e => le_trans (le_of_lt hεMin) (hεb e).1) Finset.univ
          let q : DirWalk
              (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
              (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
              ⟨n - 1, by omega⟩ (Fin.last n) :=
            .cons (⟨eShort1, Finset.mem_univ _⟩, false) rfl rfl
              (.cons (⟨eShort2, Finset.mem_univ _⟩, true) rfl rfl (.nil (Fin.last n)))
          have hq := (dirDist_attained _ _ _ hno (hconn _ _)).2 q
          have hw : q.weight (fun a => ε a.1.1) = 2 * εMin := by
            change ε eShort1 + (ε eShort2 + 0) = 2 * εMin
            rw [heps_char eShort1, heps_char eShort2]; simp; ring
          unfold undirDist undirDistOn; linarith
        have hge : 2 * εMin ≤ undirDist G ε ⟨n - 1, by omega⟩ (Fin.last n) := by
          obtain ⟨p, hpw⟩ := hdist_walk G hconn ε (fun e => (hεb e).1) ⟨n - 1, by omega⟩ (Fin.last n)
          have hlen := walk_length_ge_two_of_nonadj
            (by intro h; have := congrArg Fin.val h; simp at this; omega)
            hmiss (fun h => by have := G.src_lt_dst _ h; simp [Fin.lt_def] at this; omega) p
          have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hεb e).1)
            ∅ p (fun _ h => absurd h (Finset.notMem_empty _)) 2 (by simpa using hlen)
          rw [Finset.sum_empty, zero_add] at hwt
          rw [← hpw]; norm_num at hwt; linarith
        exact le_antisymm hle hge
      refine ⟨hconn, hmiss, hεb, (n : ℝ) * εMax, herr_eq, ?_⟩
      rw [hdist_eq]; ring
  exact ⟨hpart1, hpart2, hpart3a, hpart3b⟩

end IntervalFlowRoundingGap
