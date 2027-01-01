/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.FlowOpt

/-!
# Greedy Cumulative-Prefix Structural and Cut-Forced Walk Helpers
(`IntervalFlowRoundingGap.GreedyPrefixHelpers`)

Lemmas used in `GreedyPrefix.lean` to prove Compared Theorem 8 (claim C8), which states:
- `greedy_prefix_suboptimality_and_incompleteness`, where `R = εMax / εMin` with `0 < εMin ≤ εMax`,
  the half-widths lie in `[εMin, εMax]`, and a ratio is the greedy error over the shortest distance
  for a period whose atomic edge is missing and whose greedy derivation succeeds:
  1. Missing final period (`r = n - 1`) on connected prefix-plus-quarter graphs (`n ≥ 3`):
     exact worst-case ratio `max(1, (R + 1) / 3)`, attained on `prefixFinalWitnessGraph n`.
  2. Arbitrary missing period on connected prefix-plus-quarter graphs (`n ≥ 4`):
     exact worst-case ratio `max(1, R / 2)`, attained at `r = 2` on `prefixMidWitnessGraph n`.
  3. Connected simple span graphs:
     (a) Incompleteness (`n ≥ 3`) on `suffixStarGraph n`: greedy derivation fails for every period
         but the last, although each has a 2-edge unbiased derivation;
     (b) Arbitrary missing period (`n ≥ 4`): exact worst-case ratio `(n / 2) * R`, attained at
         `r = n - 1` on `generalPrefixWitnessGraph n`.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Structural Specifications of `greedyCumAux`, `greedyTrailingAtomic`, `greedyFindPrefixFrom` -/

lemma list_map_sum_le {α : Type} (f : α → ℝ) (M : ℝ) (hM : ∀ x, f x ≤ M)
    (L : List α) : (L.map f).sum ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := hM a
    linarith

lemma greedyCumAux_length_le {n : ℕ} (G : SpanGraph n) :
    ∀ (m : ℕ) (hm : m ≤ n) (L : List G.Edge),
      greedyCumAux G m hm = some L → L.length ≤ m := by
  intro m
  induction m with
  | zero =>
    intro _ L hL
    simp only [greedyCumAux, Option.some.injEq] at hL
    subst hL; simp
  | succ k ih =>
    intro hk L hL
    unfold greedyCumAux at hL
    split_ifs at hL with hpref hkpos hatom
    · simp only [Option.some.injEq] at hL; subst hL; simp
    · cases hrec : greedyCumAux G k (by omega) with
      | none => rw [hrec] at hL; cases hL
      | some prior =>
        rw [hrec] at hL
        simp only [Option.some.injEq] at hL
        subst hL
        have hlen := ih (by omega) prior hrec
        simp; omega

lemma greedyTrailingAtomic_length_le {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    ∀ (l : ℕ) (hl : l < n) (L : List G.Edge),
      greedyTrailingAtomic G r l hl = some L → L.length ≤ l - r.val := by
  intro l
  induction l with
  | zero =>
    intro _ L hL
    simp only [greedyTrailingAtomic, Option.some.injEq] at hL
    subst hL; simp
  | succ j ih =>
    intro hj L hL
    unfold greedyTrailingAtomic at hL
    split_ifs at hL with hlt hatom
    · cases hrec : greedyTrailingAtomic G r j (by omega) with
      | none => rw [hrec] at hL; cases hL
      | some rest =>
        rw [hrec] at hL
        simp only [Option.some.injEq] at hL
        subst hL
        have hlen := ih (by omega) rest hrec
        simp; omega
    · simp only [Option.some.injEq] at hL; subst hL; simp

/-- Structural characterization of `greedyCumAux G m hm = some L` for `m ≥ 1`:
there exists `1 ≤ j ≤ m` with `(0, j) ∈ G.edges`, NO prefix `(0, k)` for `j < k ≤ m`,
every atomic edge `(k, k + 1)` for `j ≤ k < m` in `G.edges`, and `L` consists exactly of
`e_j = (0, j)` plus those `m - j` atomic edges. -/
lemma greedyCumAux_spec {n : ℕ} (G : SpanGraph n) :
    ∀ (m : ℕ) (hm : m ≤ n) (hm1 : 1 ≤ m) (L : List G.Edge),
      greedyCumAux G m hm = some L →
      ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m)
        (hpref : ((0 : Fin (n + 1)), (⟨j, by omega⟩ : Fin (n + 1))) ∈ G.edges),
        (∀ k : ℕ, (hk : k ≤ m) → j < k →
          ((0 : Fin (n + 1)), (⟨k, by omega⟩ : Fin (n + 1))) ∉ G.edges) ∧
        (∀ k : ℕ, (hk : k < m) → j ≤ k →
          ((⟨k, by omega⟩ : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges) ∧
        (∀ ε : G.Edge → ℝ,
          (L.map ε).sum = ε ⟨(0, ⟨j, by omega⟩), hpref⟩ +
            ∑ e ∈ Finset.univ.filter (fun e : G.Edge =>
              j ≤ e.1.1.val ∧ e.1.1.val < m ∧ e.1.2.val = e.1.1.val + 1), ε e) := by
  intro m
  induction m with
  | zero => intro _ hm1; omega
  | succ k ih =>
    intro hk _ L hL
    unfold greedyCumAux at hL
    split_ifs at hL with hpref hkpos hatom
    · simp only [Option.some.injEq] at hL
      subst hL
      refine ⟨k + 1, by omega, le_rfl, hpref, fun k' hk' hlt => by omega,
        fun k' hk' hge => by omega, fun ε => ?_⟩
      have hempty : (Finset.univ.filter fun e : G.Edge =>
          k + 1 ≤ e.1.1.val ∧ e.1.1.val < k + 1 ∧ e.1.2.val = e.1.1.val + 1) = ∅ := by
        ext e; simp; omega
      rw [hempty, Finset.sum_empty, add_zero]
      simp
    · cases hrec : greedyCumAux G k (by omega) with
      | none => rw [hrec] at hL; cases hL
      | some prior =>
        rw [hrec] at hL
        simp only [Option.some.injEq] at hL
        subst hL
        obtain ⟨j, hj1, hjk, hjpref, hno, hatoms, hsum⟩ := ih (by omega) (by omega) prior hrec
        refine ⟨j, hj1, by omega, hjpref, ?_, ?_, fun ε => ?_⟩
        · intro k' hk' hlt
          by_cases hkeq : k' = k + 1
          · subst hkeq; exact hpref
          · exact hno k' (by omega) hlt
        · intro k' hk' hge
          by_cases hkeq : k' = k
          · subst hkeq; exact hatom
          · exact hatoms k' (by omega) hge
        · let ek : G.Edge := ⟨(⟨k, by omega⟩, ⟨k + 1, by omega⟩), hatom⟩
          have hfilt : (Finset.univ.filter fun e : G.Edge =>
              j ≤ e.1.1.val ∧ e.1.1.val < k + 1 ∧ e.1.2.val = e.1.1.val + 1) =
            insert ek (Finset.univ.filter fun e : G.Edge =>
              j ≤ e.1.1.val ∧ e.1.1.val < k ∧ e.1.2.val = e.1.1.val + 1) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hke : e.1.1.val = k
              · left
                apply Subtype.ext; apply Prod.ext <;> ext <;> simp [ek] <;> omega
              · right; exact ⟨h1, by omega, h3⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · simp [ek]; omega
              · exact ⟨h1, by omega, h3⟩
          have hnotmem : ek ∉ (Finset.univ.filter fun e : G.Edge =>
              j ≤ e.1.1.val ∧ e.1.1.val < k ∧ e.1.2.val = e.1.1.val + 1) := by
            simp [ek]
          rw [List.map_append, List.sum_append, hsum ε, hfilt, Finset.sum_insert hnotmem]
          simp [ek]; ring

lemma greedyTrailingAtomic_spec {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    ∀ (l : ℕ) (hl : l < n) (L : List G.Edge),
      greedyTrailingAtomic G r l hl = some L →
      (∀ k : ℕ, (hk : k ≤ l) → r.val < k →
        ((⟨k, by omega⟩ : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges) ∧
      (∀ ε : G.Edge → ℝ,
        (L.map ε).sum =
          ∑ e ∈ Finset.univ.filter (fun e : G.Edge =>
            r.val < e.1.1.val ∧ e.1.1.val ≤ l ∧ e.1.2.val = e.1.1.val + 1), ε e) := by
  intro l
  induction l with
  | zero =>
    intro _ L hL
    simp only [greedyTrailingAtomic, Option.some.injEq] at hL
    subst hL
    refine ⟨fun k hk hgt => by omega, fun ε => ?_⟩
    have hempty : (Finset.univ.filter fun e : G.Edge =>
        r.val < e.1.1.val ∧ e.1.1.val ≤ 0 ∧ e.1.2.val = e.1.1.val + 1) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]; simp
  | succ j ih =>
    intro hj L hL
    unfold greedyTrailingAtomic at hL
    split_ifs at hL with hlt hatom
    · cases hrec : greedyTrailingAtomic G r j (by omega) with
      | none => rw [hrec] at hL; cases hL
      | some rest =>
        rw [hrec] at hL
        simp only [Option.some.injEq] at hL
        subst hL
        obtain ⟨hatoms, hsum⟩ := ih (by omega) rest hrec
        refine ⟨?_, fun ε => ?_⟩
        · intro k hk hgt
          by_cases hkj : k = j + 1
          · subst hkj; exact hatom
          · exact hatoms k (by omega) hgt
        · let ej : G.Edge := ⟨(⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩), hatom⟩
          have hfilt : (Finset.univ.filter fun e : G.Edge =>
              r.val < e.1.1.val ∧ e.1.1.val ≤ j + 1 ∧ e.1.2.val = e.1.1.val + 1) =
            insert ej (Finset.univ.filter fun e : G.Edge =>
              r.val < e.1.1.val ∧ e.1.1.val ≤ j ∧ e.1.2.val = e.1.1.val + 1) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hke : e.1.1.val = j + 1
              · left
                apply Subtype.ext; apply Prod.ext <;> ext <;> simp [ej] <;> omega
              · right; exact ⟨h1, by omega, h3⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · simp [ej]; omega
              · exact ⟨h1, by omega, h3⟩
          have hnotmem : ej ∉ (Finset.univ.filter fun e : G.Edge =>
              r.val < e.1.1.val ∧ e.1.1.val ≤ j ∧ e.1.2.val = e.1.1.val + 1) := by
            simp [ej]
          rw [List.map_append, List.sum_append, hsum ε, hfilt, Finset.sum_insert hnotmem]
          simp [ej]; ring
    · simp only [Option.some.injEq] at hL
      subst hL
      refine ⟨fun k hk hgt => by omega, fun ε => ?_⟩
      have hempty : (Finset.univ.filter fun e : G.Edge =>
          r.val < e.1.1.val ∧ e.1.1.val ≤ j + 1 ∧ e.1.2.val = e.1.1.val + 1) = ∅ := by
        ext e; simp; intro h1 h2; omega
      rw [hempty, Finset.sum_empty]; simp

lemma greedyTrailingAtomic_isSome_of_forall {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    ∀ (l : ℕ) (hl : l < n),
      (∀ k : ℕ, (hk : k ≤ l) → r.val < k →
        ((⟨k, by omega⟩ : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges) →
      ∃ L, greedyTrailingAtomic G r l hl = some L := by
  intro l
  induction l with
  | zero => intro _ _; exact ⟨[], rfl⟩
  | succ j ih =>
    intro hj hall
    unfold greedyTrailingAtomic
    by_cases hlt : r.val < j + 1
    · have hatom := hall (j + 1) le_rfl hlt
      obtain ⟨rest, hrest⟩ := ih (by omega) (fun k hk hgt => hall k (by omega) hgt)
      simp only [hlt, ↓reduceDIte, hatom, hrest]
      exact ⟨rest ++ [⟨(⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩), hatom⟩], rfl⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨[], rfl⟩

lemma greedyFindPrefixFrom_spec {n : ℕ} (G : SpanGraph n) (r : Fin n) :
    ∀ (rem cur : ℕ) (hsum : cur + rem = n) (hge : r.val ≤ cur) (S : List G.Edge),
      greedyFindPrefixFrom G r rem cur hsum = some S →
      ∃ (l : ℕ) (hl : l < n) (hlge : cur ≤ l)
        (hpref : ((0 : Fin (n + 1)), (⟨l + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges)
        (after : List G.Edge),
        S = ⟨(0, ⟨l + 1, by omega⟩), hpref⟩ :: after ∧
        greedyTrailingAtomic G r l hl = some after ∧
        (∀ k : ℕ, (_ : cur ≤ k) → (hkl : k < l) →
          ((0 : Fin (n + 1)), (⟨k + 1, by omega⟩ : Fin (n + 1))) ∉ G.edges) := by
  intro rem
  induction rem with
  | zero => intro cur hsum _ S hS; simp [greedyFindPrefixFrom] at hS
  | succ rem' ih =>
    intro cur hsum hge S hS
    unfold greedyFindPrefixFrom at hS
    split_ifs at hS with hpref
    · cases htr : greedyTrailingAtomic G r cur (by omega) with
      | some after =>
        rw [htr] at hS
        simp only [Option.some.injEq] at hS
        subst hS
        exact ⟨cur, by omega, le_rfl, hpref, after, rfl, htr, fun k h1 h2 => by omega⟩
      | none =>
        rw [htr] at hS
        obtain ⟨l, hl, hlge, hlpref, after, hSeq, hafter, hno⟩ :=
          ih (cur + 1) (by omega) (by omega) S hS
        -- Impossible! Because `greedyTrailingAtomic G r l = some after` implies all trailing atomic
        -- edges up to `cur < l` are present, so `greedyTrailingAtomic G r cur` cannot be `none`!
        obtain ⟨hatoms, _⟩ := greedyTrailingAtomic_spec G r l hl after hafter
        obtain ⟨Lcur, hLcur⟩ := greedyTrailingAtomic_isSome_of_forall G r cur (by omega)
          (fun k hk hgt => hatoms k (by omega) hgt)
        rw [htr] at hLcur
        cases hLcur
    · obtain ⟨l, hl, hlge, hlpref, after, hSeq, hafter, hno⟩ :=
        ih (cur + 1) (by omega) (by omega) S hS
      refine ⟨l, hl, by omega, hlpref, after, hSeq, hafter, fun k hk1 hk2 => ?_⟩
      by_cases hkc : k = cur
      · subst hkc; exact hpref
      · exact hno k (by omega) hk2

/-! ### 2. Walk Weight Lower Bounds via Cut-Forced Edges and 0-Separation -/

/-- Sum of edge weights of a subset `F ⊆ G.Edge` whose every edge is traversed at least once
by `p`, plus at least `k` arcs outside `F`, lower-bounds `p.weight`. -/
lemma walk_weight_ge_forced_plus_extra {n : ℕ} {G : SpanGraph n}
    (ε : G.Edge → ℝ) (εMin : ℝ) (hεMin : 0 < εMin) (hε_ge : ∀ e, εMin ≤ ε e)
    (F : Finset G.Edge) {u v : Fin (n + 1)}
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v)
    (hforced : ∀ e ∈ F, ∃ a ∈ p.arcs, a.1.1 = e)
    (k : ℕ) (hextra : k ≤ (p.arcs.filter fun a => decide (a.1.1 ∉ F)).length) :
    (∑ e ∈ F, ε e) + (k : ℝ) * εMin ≤ p.weight (fun a => ε a.1.1) := by
  have hεnn : ∀ e, 0 ≤ ε e := fun e => le_trans (le_of_lt hεMin) (hε_ge e)
  have hwt_eq : p.weight (fun a => ε a.1.1) = (p.arcs.map fun a => ε a.1.1).sum := by
    clear hforced hextra
    induction p with
    | nil _ => rfl
    | cons a _ _ rest ih => simp only [DirWalk.weight, DirWalk.arcs, List.map_cons, List.sum_cons, ih]
  rw [hwt_eq]
  -- Split `p.arcs` into arcs in `F` and arcs outside `F`
  have hsplit : ∀ (L : List (↥(Finset.univ : Finset G.Edge) × Bool)),
      (L.map fun a => ε a.1.1).sum =
        ((L.filter fun a => decide (a.1.1 ∈ F)).map fun a => ε a.1.1).sum +
        ((L.filter fun a => decide (a.1.1 ∉ F)).map fun a => ε a.1.1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      by_cases ha : a.1.1 ∈ F
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true ha,
          decide_eq_false (not_not.mpr ha), ↓reduceIte, Bool.false_eq_true, ih]
        ring
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_false ha,
          decide_eq_true ha, ↓reduceIte, Bool.false_eq_true, ih]
        ring
  rw [hsplit p.arcs]
  -- Lower bound the `F`-part by `∑ e ∈ F, ε e`
  have hF_le : ∀ (S : Finset G.Edge) (L : List (↥(Finset.univ : Finset G.Edge) × Bool)),
      (∀ e ∈ S, ∃ a ∈ L, a.1.1 = e) →
      (∑ e ∈ S, ε e) ≤ (L.map fun a => ε a.1.1).sum := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro L _; simp only [Finset.sum_empty]
      exact List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact hεnn a.1.1)
    | @insert e₀ S' he₀ ih =>
      intro L hcov
      -- Split `L` into `a.1.1 = e₀` (nonempty, sum ≥ ε e₀) and `a.1.1 ≠ e₀` (covers `S'`)
      have hsp : (L.map fun a => ε a.1.1).sum =
          ((L.filter fun a => decide (a.1.1 = e₀)).map fun a => ε a.1.1).sum +
          ((L.filter fun a => decide (a.1.1 ≠ e₀)).map fun a => ε a.1.1).sum := by
        clear ih hcov
        induction L with
        | nil => simp
        | cons a rest ihL =>
          by_cases ha : a.1.1 = e₀
          · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true ha,
              decide_eq_false (not_not.mpr ha), ↓reduceIte, Bool.false_eq_true, ihL]
            ring
          · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_false ha,
              decide_eq_true ha, ↓reduceIte, Bool.false_eq_true, ihL]
            ring
      rw [Finset.sum_insert he₀, hsp]
      have h1 : ε e₀ ≤ ((L.filter fun a => decide (a.1.1 = e₀)).map fun a => ε a.1.1).sum := by
        obtain ⟨a₀, ha₀L, ha₀eq⟩ := hcov e₀ (Finset.mem_insert_self e₀ S')
        have hmem : a₀ ∈ L.filter (fun a => decide (a.1.1 = e₀)) :=
          List.mem_filter.mpr ⟨ha₀L, decide_eq_true ha₀eq⟩
        have hge_elem : ∀ (M : List (↥(Finset.univ : Finset G.Edge) × Bool)),
            a₀ ∈ M → ε a₀.1.1 ≤ (M.map fun a => ε a.1.1).sum := by
          intro M hM
          induction M with
          | nil => cases hM
          | cons b rest ihM =>
            simp only [List.mem_cons] at hM
            simp only [List.map_cons, List.sum_cons]
            rcases hM with rfl | htail
            · linarith [List.sum_nonneg (l := rest.map fun a => ε a.1.1)
                (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact hεnn c.1.1)]
            · linarith [hεnn b.1.1, ihM htail]
        have hres := hge_elem _ hmem
        rw [ha₀eq] at hres
        exact hres
      have h2 : (∑ e ∈ S', ε e) ≤
          ((L.filter fun a => decide (a.1.1 ≠ e₀)).map fun a => ε a.1.1).sum := by
        apply ih
        intro e heS'
        obtain ⟨a, haL, haeq⟩ := hcov e (Finset.mem_insert_of_mem heS')
        refine ⟨a, List.mem_filter.mpr ⟨haL, decide_eq_true ?_⟩, haeq⟩
        intro h; exact he₀ (h ▸ haeq ▸ heS')
      linarith
  have hpart1 : (∑ e ∈ F, ε e) ≤
      ((p.arcs.filter fun a => decide (a.1.1 ∈ F)).map fun a => ε a.1.1).sum := by
    apply hF_le F
    intro e heF
    obtain ⟨a, ha, hae⟩ := hforced e heF
    exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (hae.symm ▸ heF)⟩, hae⟩
  have hpart2 : (k : ℝ) * εMin ≤
      ((p.arcs.filter fun a => decide (a.1.1 ∉ F)).map fun a => ε a.1.1).sum := by
    have hmin_list : ∀ (M : List (↥(Finset.univ : Finset G.Edge) × Bool)),
        (M.length : ℝ) * εMin ≤ (M.map fun a => ε a.1.1).sum := by
      intro M
      induction M with
      | nil => simp
      | cons a rest ihM =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have := hε_ge a.1.1
        linarith
    have hkR : (k : ℝ) ≤ ((p.arcs.filter fun a => decide (a.1.1 ∉ F)).length : ℝ) := by
      exact_mod_cast hextra
    exact (mul_le_mul_of_nonneg_right hkR (le_of_lt hεMin)).trans (hmin_list _)
  linarith

/-- Any walk crossing a vertex cut `P u ∧ ¬ P v` must traverse at least one edge crossing `P`. -/
lemma walk_crosses_cut {n : ℕ} {G : SpanGraph n}
    (P : Fin (n + 1) → Prop) {u v : Fin (n + 1)}
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v)
    (hu : P u) (hv : ¬ P v) :
    ∃ a ∈ p.arcs, (P a.1.1.1.1 ∧ ¬ P a.1.1.1.2) ∨ (¬ P a.1.1.1.1 ∧ P a.1.1.1.2) := by
  induction p with
  | nil x => exact absurd hu hv
  | @cons x y z a hs hd rest ih =>
    by_cases hy : P y
    · obtain ⟨c, hc, hcross⟩ := ih hy hv
      exact ⟨c, List.mem_cons_of_mem _ hc, hcross⟩
    · refine ⟨a, List.mem_cons_self, ?_⟩
      rcases a with ⟨⟨e, _⟩, b⟩
      cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
      · rw [hs, hd]; exact Or.inr ⟨hy, hu⟩
      · rw [hs, hd]; exact Or.inl ⟨hu, hy⟩

/-- Any walk from `u` to `v` (`u ≠ v`) with `(u, v) ∉ G.edges` and `(v, u) ∉ G.edges` has length `≥ 2`. -/
lemma walk_length_ge_two_of_nonadj {n : ℕ} {G : SpanGraph n} {u v : Fin (n + 1)}
    (hne : u ≠ v) (huv : (u, v) ∉ G.edges) (hvu : (v, u) ∉ G.edges)
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v) :
    2 ≤ p.arcs.length := by
  cases p with
  | nil _ => exact absurd rfl hne
  | cons a hs hd rest =>
    cases rest with
    | nil _ =>
      rcases a with ⟨⟨e, _⟩, b⟩
      cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
      · exact absurd (by rw [← hs, ← hd]; exact e.2) hvu
      · exact absurd (by rw [← hs, ← hd]; exact e.2) huv
    | cons _ _ _ _ => simp only [DirWalk.arcs, List.length_cons]; omega

/-- Any walk crossing a cut `P u ∧ ¬ P v` where every crossing edge has one endpoint `0`
must visit `0` and splits into a prefix to `0` and a suffix from `0` whose arcs partition `p.arcs`. -/
lemma walk_split_at_zero {n : ℕ} {G : SpanGraph n}
    (P : Fin (n + 1) → Prop)
    (hcross : ∀ e : G.Edge, ((P e.1.1 ∧ ¬ P e.1.2) ∨ (¬ P e.1.1 ∧ P e.1.2)) → e.1.1 = 0)
    {u v : Fin (n + 1)}
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v)
    (hu : P u) (hv : ¬ P v) :
    ∃ (p1 : DirWalk
        (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u 0)
      (p2 : DirWalk
        (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) 0 v),
      ∀ w : (↥(Finset.univ : Finset G.Edge) × Bool) → ℝ,
        p.weight w = p1.weight w + p2.weight w := by
  induction p with
  | nil _ => exact absurd hu hv
  | @cons x y z a hs hd rest ih =>
    by_cases hy : P y
    · obtain ⟨p1, p2, hwt⟩ := ih hy hv
      exact ⟨.cons a hs hd p1, p2, fun w => by
        simp only [DirWalk.weight]; rw [hwt w]; ring⟩
    · have h0 : a.1.1.1.1 = 0 := by
        apply hcross a.1.1
        rcases a with ⟨⟨e, _⟩, b⟩
        cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
        · rw [hs, hd]; exact Or.inr ⟨hy, hu⟩
        · rw [hs, hd]; exact Or.inl ⟨hu, hy⟩
      rcases a with ⟨⟨e, he⟩, b⟩
      dsimp only at h0
      cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
      · -- backward: `x = e.2`, `y = e.1 = 0`!
        have hy0 : y = 0 := hd.symm.trans h0
        subst hy0
        exact ⟨.cons (⟨e, he⟩, false) hs hd (.nil 0), rest,
          fun w => by simp [DirWalk.weight]⟩
      · -- forward: `x = e.1 = 0`!
        have hx0 : x = 0 := hs.symm.trans h0
        subst hx0
        exact ⟨.nil 0, .cons (⟨e, he⟩, true) hs hd rest,
          fun w => by simp [DirWalk.weight]⟩

/-! ### 3. Prefix-Plus-Quarter Side Bounds (Theorems 8(1) and 8(2)) -/

/-- Left-side bound on a prefix-plus-quarter graph `G` with half-widths in `[εMin, εMax]`, `εMin > 0`,
for `r ≥ 1` with `(r, r + 1) ∉ G.edges`, where `greedyCumAux` succeeds with error `err_L`. For each
walk `p` from `r.castSucc` to `0` there is `C_L ≥ 0` with `err_L ≤ C_L + εMax` such that
`err_L ≤ p.weight` or `C_L + 2 * εMin ≤ p.weight`. -/
lemma prefixQuarter_left_side_bound {n : ℕ} {G : SpanGraph n}
    (hpq : IsPrefixQuarterGraph G) (r : Fin n) (hr : 1 ≤ r.val)
    (hmiss : (r.castSucc, r.succ) ∉ G.edges)
    (ε : G.Edge → ℝ) (εMin εMax : ℝ) (hεMin : 0 < εMin)
    (hε : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax)
    (prior : List G.Edge) (hcum : greedyCumAux G r.val (by omega) = some prior)
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      r.castSucc 0) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧
      (prior.map ε).sum ≤ C_L + εMax ∧
      ((prior.map ε).sum ≤ p.weight (fun a => ε a.1.1) ∨
        C_L + 2 * εMin ≤ p.weight (fun a => ε a.1.1)) := by
  obtain ⟨j, hj1, hjr, hjpref, hno, hatoms, hsum⟩ :=
    greedyCumAux_spec G r.val (by omega) hr prior hcum
  let F_L : Finset G.Edge := Finset.univ.filter fun e : G.Edge =>
    j ≤ e.1.1.val ∧ e.1.1.val < r.val ∧ e.1.2.val = e.1.1.val + 1
  let ej : G.Edge := ⟨(0, ⟨j, by omega⟩), hjpref⟩
  set C_L : ℝ := ∑ e ∈ F_L, ε e
  have hCL_nn : 0 ≤ C_L := Finset.sum_nonneg fun e _ => le_trans (le_of_lt hεMin) (hε e).1
  have herr_eq : (prior.map ε).sum = C_L + ε ej := by
    rw [hsum ε]; ring
  have herr_le : (prior.map ε).sum ≤ C_L + εMax := by linarith [(hε ej).2]
  -- Every edge `e ∈ F_L` is cut-forced in `p`!
  have hforced : ∀ e ∈ F_L, ∃ a ∈ p.arcs, a.1.1 = e := by
    intro e heF
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp heF).2
    let P : Fin (n + 1) → Prop := fun v => e.1.1.val < v.val ∧ v.val ≤ r.val
    have hu : P r.castSucc := ⟨by simp; omega, le_rfl⟩
    have hv : ¬ P 0 := by simp [P]
    obtain ⟨a, ha, hcr⟩ := walk_crosses_cut P p hu hv
    refine ⟨a, ha, ?_⟩
    have ha_pq := hpq a.1.1.1 a.1.1.2
    have hlt := G.src_lt_dst a.1.1.1 a.1.1.2
    simp only [Fin.lt_def] at hlt
    rcases ha_pq with ha0 | ha_atom
    · -- `a.1.1.1.1 = 0`: impossible because `0 ∉ P` and no `(0, k)` for `j < k ≤ r`!
      have hnot0 : ¬ P a.1.1.1.1 := by rw [ha0]; simp [P]
      rcases hcr with ⟨hP1, _⟩ | ⟨_, hP2⟩
      · exact absurd hP1 hnot0
      · have hmem : ((0 : Fin (n + 1)), (⟨a.1.1.1.2.val, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
          have : (0, (⟨a.1.1.1.2.val, by omega⟩ : Fin (n + 1))) = a.1.1.1 := by
            apply Prod.ext
            · exact ha0.symm
            · ext; rfl
          rw [this]; exact a.1.1.2
        exact absurd hmem (hno a.1.1.1.2.val hP2.2 (by omega))
    · -- `a.1.1.1.2.val = a.1.1.1.1.val + 1`: can only cross `P` at `(e.1.1, e.1.2)` (since `(r, r+1)` missing!)
      rcases hcr with ⟨hP1, hnotP2⟩ | ⟨hnotP1, hP2⟩
      · have hreq : a.1.1.1.1.val = r.val := by simp only [P] at hP1 hnotP2; omega
        have heq : a.1.1.1 = (r.castSucc, r.succ) := by
          apply Prod.ext <;> ext <;> simp <;> omega
        exact absurd (heq ▸ a.1.1.2) hmiss
      · apply Subtype.ext; apply Prod.ext <;> ext <;> simp only [P] at hnotP1 hP2 <;> omega
  -- Case split on whether `p` uses `ej = (0, j)`!
  by_cases hej : ∃ a ∈ p.arcs, a.1.1 = ej
  · have hF' : ∀ e ∈ insert ej F_L, ∃ a ∈ p.arcs, a.1.1 = e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hmem
      · exact hej
      · exact hforced e hmem
    have hej_not : ej ∉ F_L := by simp [F_L, ej]; omega
    have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hε e).1)
      (insert ej F_L) p hF' 0 (Nat.zero_le _)
    rw [Finset.sum_insert hej_not, Nat.cast_zero, zero_mul, add_zero] at hwt
    exact ⟨C_L, hCL_nn, herr_le, Or.inl (by linarith)⟩
  · -- `p` avoids `ej = (0, j)`: it MUST traverse at least 2 arcs outside `F_L`!
    -- Specifically, `p` crosses the cut `{0}` (vertex `0` vs `v ≠ 0`) using some arc `a_0 ∉ F_L`
    -- (since every edge in `F_L` has `e.1.1 ≥ j ≥ 1`), and `a_0 ≠ ej`, so the other endpoint `w` of
    -- `a_0` satisfies `w ≠ 0` and `w ≠ j`!
    -- Then `p` ALSO crosses the cut `{v : v.val ≤ j ∧ v ≠ 0}` vs `{0} ∪ {v : v.val > j}`?
    -- Wait: simpler! Consider `S_ge := {v : j ≤ v.val ∧ v.val ≤ r.val}`: `r ∈ S_ge`, `0 ∉ S_ge`,
    -- and the ONLY edges leaving `S_ge` are NOT in `F_L` (all edges of `F_L` have BOTH endpoints in `S_ge`!).
    -- Let `a_1` be an arc of `p` crossing `S_ge` (so `a_1 ∉ F_L`). Can `a_1` also be incident to `0`?
    -- If `a_1` is incident to `0`, its other endpoint `b ∈ S_ge` has `j ≤ b ≤ r`.
    -- Since `(0, k) ∉ G` for `j < k ≤ r`, we MUST have `b = j`, i.e., `a_1.1.1 = ej`, CONTRADICTION!
    -- THEREFORE `a_1` is NOT incident to `0`!
    -- Meanwhile, `p` MUST also traverse an arc `a_0` incident to `0` (crossing `{v : v ≠ 0}`), and
    -- `a_0 ∉ F_L` (since every edge of `F_L` has `src ≥ j ≥ 1 > 0`).
    -- Since `a_0` is incident to `0` and `a_1` is NOT incident to `0`, `a_0 ≠ a_1`, giving ≥ 2 arcs outside `F_L`!!
    push Not at hej
    have hnot_zero_F : ∀ e ∈ F_L, e.1.1 ≠ 0 ∧ e.1.2 ≠ 0 := by
      intro e heF
      have ⟨h1, _, h3⟩ := (Finset.mem_filter.mp heF).2
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_zero] at hv <;> omega
    -- Arc `a_0` incident to `0`
    obtain ⟨a0, ha0_mem, ha0_cr⟩ := walk_crosses_cut (fun v : Fin (n + 1) => v ≠ 0) p
      (by intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_zero] at this; omega) (by simp)
    have ha0_inc0 : a0.1.1.1.1 = 0 := by
      have hlt := G.src_lt_dst a0.1.1.1 a0.1.1.2
      simp only [Fin.lt_def] at hlt
      rcases ha0_cr with ⟨_, h0⟩ | ⟨h0, _⟩
      · have hv := congrArg Fin.val (not_not.mp h0); simp only [Fin.val_zero] at hv; omega
      · exact not_not.mp h0
    have ha0_notF : a0.1.1 ∉ F_L := fun h => (hnot_zero_F _ h).1 ha0_inc0
    -- Arc `a_1` crossing `S_ge := {v : j ≤ v.val ∧ v.val ≤ r.val}`
    let Sge : Fin (n + 1) → Prop := fun v => j ≤ v.val ∧ v.val ≤ r.val
    obtain ⟨a1, ha1_mem, ha1_cr⟩ := walk_crosses_cut Sge p ⟨hjr, le_rfl⟩ (by simp [Sge]; omega)
    have ha1_notF : a1.1.1 ∉ F_L := by
      intro hF
      have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hF).2
      have hp1 : Sge a1.1.1.1.1 := ⟨h1, by omega⟩
      have hp2 : Sge a1.1.1.1.2 := ⟨by omega, by omega⟩
      rcases ha1_cr with ⟨_, hnot⟩ | ⟨hnot, _⟩
      · exact hnot hp2
      · exact hnot hp1
    have ha1_ne0 : a1.1.1.1.1 ≠ 0 := by
      intro h0
      have hnot0 : ¬ Sge a1.1.1.1.1 := by rw [h0]; simp [Sge]; omega
      rcases ha1_cr with ⟨hP1, _⟩ | ⟨_, hP2⟩
      · exact hnot0 hP1
      · by_cases hbj : a1.1.1.1.2.val = j
        · have heq : a1.1.1 = ej := by
            apply Subtype.ext; apply Prod.ext
            · exact h0
            · ext; exact hbj
          exact hej a1 ha1_mem heq
        · have hmem : ((0 : Fin (n + 1)), (⟨a1.1.1.1.2.val, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
            have : (0, (⟨a1.1.1.1.2.val, by omega⟩ : Fin (n + 1))) = a1.1.1.1 := by
              apply Prod.ext; exact h0.symm; ext; rfl
            rw [this]; exact a1.1.1.2
          exact hno a1.1.1.1.2.val hP2.2 (by omega) hmem
    have ha01_ne : a0 ≠ a1 := fun h => ha1_ne0 (h ▸ ha0_inc0)
    -- Two distinct elements `a0, a1` in `p.arcs.filter (· ∉ F_L)` ⇒ length ≥ 2!
    have hextra2 : 2 ≤ (p.arcs.filter fun a => decide (a.1.1 ∉ F_L)).length := by
      have hm0 : a0 ∈ p.arcs.filter fun a => decide (a.1.1 ∉ F_L) :=
        List.mem_filter.mpr ⟨ha0_mem, decide_eq_true ha0_notF⟩
      have hm1 : a1 ∈ p.arcs.filter fun a => decide (a.1.1 ∉ F_L) :=
        List.mem_filter.mpr ⟨ha1_mem, decide_eq_true ha1_notF⟩
      cases hf : p.arcs.filter fun a => decide (a.1.1 ∉ F_L) with
      | nil => rw [hf] at hm0; cases hm0
      | cons x rest =>
        cases rest with
        | nil =>
          rw [hf] at hm0 hm1
          simp only [List.mem_singleton] at hm0 hm1
          exact absurd (hm0.trans hm1.symm) ha01_ne
        | cons y tail => simp only [List.length_cons]; omega
    have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hε e).1)
      F_L p hforced 2 hextra2
    exact ⟨C_L, hCL_nn, herr_le, Or.inr (by norm_num at hwt; linarith)⟩

/-- Right-side bound on a prefix-plus-quarter graph `G` with half-widths in `[εMin, εMax]`,
`εMin > 0`, and `(r, r + 1) ∉ G.edges`, where `greedyFindPrefixFrom` succeeds with error `err_R`. For
each walk `p` from `0` to `r.succ` there is `C_R ≥ 0` with `err_R ≤ C_R + εMax` such that
`err_R ≤ p.weight` or `C_R + 2 * εMin ≤ p.weight`. -/
lemma prefixQuarter_right_side_bound {n : ℕ} {G : SpanGraph n}
    (hpq : IsPrefixQuarterGraph G) (r : Fin n)
    (hmiss : (r.castSucc, r.succ) ∉ G.edges)
    (ε : G.Edge → ℝ) (εMin εMax : ℝ) (hεMin : 0 < εMin)
    (hε : ∀ e, εMin ≤ ε e ∧ ε e ≤ εMax)
    (pref : G.Edge) (after : List G.Edge)
    (hfind : greedyFindPrefixFrom G r (n - r.val) r.val (by omega) = some (pref :: after))
    (p : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      0 r.succ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ((pref :: after).map ε).sum ≤ C_R + εMax ∧
      (((pref :: after).map ε).sum ≤ p.weight (fun a => ε a.1.1) ∨
        C_R + 2 * εMin ≤ p.weight (fun a => ε a.1.1)) := by
  obtain ⟨l, hl, hlge, hlpref, after', hSeq, hafter, hno⟩ :=
    greedyFindPrefixFrom_spec G r (n - r.val) r.val (by omega) le_rfl (pref :: after) hfind
  simp only [List.cons.injEq] at hSeq
  rcases hSeq with ⟨rfl, rfl⟩
  obtain ⟨_, hsum_after⟩ := greedyTrailingAtomic_spec G r l hl after hafter
  let F_R : Finset G.Edge := Finset.univ.filter fun e : G.Edge =>
    r.val < e.1.1.val ∧ e.1.1.val ≤ l ∧ e.1.2.val = e.1.1.val + 1
  let el : G.Edge := ⟨(0, ⟨l + 1, by omega⟩), hlpref⟩
  set C_R : ℝ := ∑ e ∈ F_R, ε e
  have hCR_nn : 0 ≤ C_R := Finset.sum_nonneg fun e _ => le_trans (le_of_lt hεMin) (hε e).1
  have herr_eq : ((el :: after).map ε).sum = C_R + ε el := by
    simp only [List.map_cons, List.sum_cons, hsum_after ε]; ring
  have herr_le : ((el :: after).map ε).sum ≤ C_R + εMax := by linarith [(hε el).2]
  -- Every edge `e ∈ F_R` is cut-forced in `p`!
  have hforced : ∀ e ∈ F_R, ∃ a ∈ p.arcs, a.1.1 = e := by
    intro e heF
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp heF).2
    let P : Fin (n + 1) → Prop := fun v => r.val < v.val ∧ v.val ≤ e.1.1.val
    have hu : ¬ P 0 := by simp [P]
    have hv : P r.succ := ⟨by simp, by simp; omega⟩
    obtain ⟨a, ha, hcr⟩ := walk_crosses_cut (fun v => ¬ P v) p hu (not_not.mpr hv)
    refine ⟨a, ha, ?_⟩
    have ha_pq := hpq a.1.1.1 a.1.1.2
    have hlt := G.src_lt_dst a.1.1.1 a.1.1.2
    simp only [Fin.lt_def] at hlt
    rcases ha_pq with ha0 | ha_atom
    · have hnot0 : ¬ P a.1.1.1.1 := by rw [ha0]; simp [P]
      rcases hcr with ⟨_, hP2⟩ | ⟨hP1, _⟩
      · have hP2' : P a.1.1.1.2 := not_not.mp hP2
        have hklt : a.1.1.1.2.val - 1 < l := by omega
        have hmem : ((0 : Fin (n + 1)), (⟨(a.1.1.1.2.val - 1) + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
          have : (0, (⟨(a.1.1.1.2.val - 1) + 1, by omega⟩ : Fin (n + 1))) = a.1.1.1 := by
            apply Prod.ext; exact ha0.symm; ext; dsimp; omega
          rw [this]; exact a.1.1.2
        exact absurd hmem (hno (a.1.1.1.2.val - 1) (by omega) hklt)
      · exact absurd (not_not.mp hP1) hnot0
    · rcases hcr with ⟨hnotP1, hP2⟩ | ⟨hP1, hnotP2⟩
      · have hP2' : P a.1.1.1.2 := not_not.mp hP2
        have heq : a.1.1.1 = (r.castSucc, r.succ) := by
          apply Prod.ext <;> ext <;> simp only [P] at hnotP1 hP2' <;> simp <;> omega
        exact absurd (heq ▸ a.1.1.2) hmiss
      · have hP1' : P a.1.1.1.1 := not_not.mp hP1
        apply Subtype.ext; apply Prod.ext <;> ext <;> simp only [P] at hP1' hnotP2 <;> omega
  by_cases hel : ∃ a ∈ p.arcs, a.1.1 = el
  · have hF' : ∀ e ∈ insert el F_R, ∃ a ∈ p.arcs, a.1.1 = e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hmem
      · exact hel
      · exact hforced e hmem
    have hel_not : el ∉ F_R := by simp [F_R, el]
    have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hε e).1)
      (insert el F_R) p hF' 0 (Nat.zero_le _)
    rw [Finset.sum_insert hel_not, Nat.cast_zero, zero_mul, add_zero] at hwt
    exact ⟨C_R, hCR_nn, herr_le, Or.inl (by linarith)⟩
  · push Not at hel
    have hnot_zero_F : ∀ e ∈ F_R, e.1.1 ≠ 0 ∧ e.1.2 ≠ 0 := by
      intro e heF
      have ⟨h1, _, h3⟩ := (Finset.mem_filter.mp heF).2
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_zero] at hv <;> omega
    -- Arc `a_0` incident to `0`
    obtain ⟨a0, ha0_mem, ha0_cr⟩ := walk_crosses_cut (fun v : Fin (n + 1) => v = 0) p
      rfl (by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_zero] at this; omega)
    have ha0_inc0 : a0.1.1.1.1 = 0 := by
      have hlt := G.src_lt_dst a0.1.1.1 a0.1.1.2
      simp only [Fin.lt_def] at hlt
      rcases ha0_cr with ⟨h0, _⟩ | ⟨_, h0⟩
      · exact h0
      · have hv := congrArg Fin.val h0; simp only [Fin.val_zero] at hv; omega
    have ha0_notF : a0.1.1 ∉ F_R := fun h => (hnot_zero_F _ h).1 ha0_inc0
    -- Arc `a_1` crossing `S_le := {v : r.val < v.val ∧ v.val ≤ l + 1}`
    let Sle : Fin (n + 1) → Prop := fun v => r.val < v.val ∧ v.val ≤ l + 1
    obtain ⟨a1, ha1_mem, ha1_cr⟩ := walk_crosses_cut (fun v => ¬ Sle v) p
      (by simp [Sle]) (not_not.mpr ⟨by simp, by simp; omega⟩)
    have ha1_notF : a1.1.1 ∉ F_R := by
      intro hF
      have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hF).2
      have hp1 : Sle a1.1.1.1.1 := ⟨h1, by omega⟩
      have hp2 : Sle a1.1.1.1.2 := ⟨by omega, by omega⟩
      rcases ha1_cr with ⟨hnot, _⟩ | ⟨_, hnot⟩
      · exact hnot hp1
      · exact hnot hp2
    have ha1_ne0 : a1.1.1.1.1 ≠ 0 := by
      intro h0
      have hnot0 : ¬ Sle a1.1.1.1.1 := by rw [h0]; simp [Sle]
      rcases ha1_cr with ⟨_, hP2⟩ | ⟨hP1, _⟩
      · have hP2' : Sle a1.1.1.1.2 := not_not.mp hP2
        by_cases hbl : a1.1.1.1.2.val = l + 1
        · have heq : a1.1.1 = el := by
            apply Subtype.ext; apply Prod.ext
            · exact h0
            · ext; exact hbl
          exact hel a1 ha1_mem heq
        · have hmem : ((0 : Fin (n + 1)), (⟨(a1.1.1.1.2.val - 1) + 1, by omega⟩ : Fin (n + 1))) ∈ G.edges := by
            have : (0, (⟨(a1.1.1.1.2.val - 1) + 1, by omega⟩ : Fin (n + 1))) = a1.1.1.1 := by
              apply Prod.ext; exact h0.symm; ext; dsimp; omega
            rw [this]; exact a1.1.1.2
          exact hno (a1.1.1.1.2.val - 1) (by omega) (by omega) hmem
      · exact absurd (not_not.mp hP1) hnot0
    have ha01_ne : a0 ≠ a1 := fun h => ha1_ne0 (h ▸ ha0_inc0)
    have hextra2 : 2 ≤ (p.arcs.filter fun a => decide (a.1.1 ∉ F_R)).length := by
      have hm0 : a0 ∈ p.arcs.filter fun a => decide (a.1.1 ∉ F_R) :=
        List.mem_filter.mpr ⟨ha0_mem, decide_eq_true ha0_notF⟩
      have hm1 : a1 ∈ p.arcs.filter fun a => decide (a.1.1 ∉ F_R) :=
        List.mem_filter.mpr ⟨ha1_mem, decide_eq_true ha1_notF⟩
      cases hf : p.arcs.filter fun a => decide (a.1.1 ∉ F_R) with
      | nil => rw [hf] at hm0; cases hm0
      | cons x rest =>
        cases rest with
        | nil =>
          rw [hf] at hm0 hm1
          simp only [List.mem_singleton] at hm0 hm1
          exact absurd (hm0.trans hm1.symm) ha01_ne
        | cons y tail => simp only [List.length_cons]; omega
    have hwt := walk_weight_ge_forced_plus_extra ε εMin hεMin (fun e => (hε e).1)
      F_R p hforced 2 hextra2
    exact ⟨C_R, hCR_nn, herr_le, Or.inr (by norm_num at hwt; linarith)⟩


end IntervalFlowRoundingGap
