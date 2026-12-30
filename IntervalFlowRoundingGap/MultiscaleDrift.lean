/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Multi-Scale Tolerance-Graph Transitivity, Drift Maxima, and Greedy Clique Partitioning
(`IntervalFlowRoundingGap.MultiscaleDrift`)

Proves Compared Theorems 11 and 12, both for even `B ≥ 2`, `K ≥ 1` and `U = B^K`:
- `multiscale_tolerance_transitivity_and_drift` (Theorem 11): transitivity iff `(B, K) = (2, 1)`,
  exact zero-absorption interval `[-U/2, U/2 - 1]`, `U ≥ 6` zero-bridge non-edge chain, and exact
  2-step positive drift maxima (`3 - 2/U` if `B ≥ 4`, `4` if `B = 2 ≤ K`, `2` if `(B, K) = (2, 1)`).
- `greedy_clique_partition_cluster_characterization` (Theorem 12): cluster-graph iff
  characterization of priority-order independence for greedy clique partitioning, and, for `s ≥ 1`
  shared spans, positive (`B ≥ 4`) / zero-bridge (`U ≥ 6`) induced-`P_3` tags under `∼_{B,K}`.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Properties of `inferredScale` and `simBK` -/

lemma inferredScale_pos (B K : ℕ) (v : ℤ) : 1 ≤ inferredScale B K v := by
  unfold inferredScale
  have hmem : (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)) ∈
      Finset.univ.filter (fun k : Fin (K + 1) => ((B ^ k.val : ℕ) : ℤ) ∣ v) := by
    simp
  have hle := Finset.le_sup' (f := fun k : Fin (K + 1) => B ^ k.val) hmem
  simpa using hle

lemma inferredScale_exists_pow (B K : ℕ) (v : ℤ) :
    ∃ k : ℕ, k ≤ K ∧ inferredScale B K v = B ^ k ∧ ((B ^ k : ℕ) : ℤ) ∣ v := by
  unfold inferredScale
  have hne : (Finset.univ.filter fun k : Fin (K + 1) =>
      ((B ^ k.val : ℕ) : ℤ) ∣ v).Nonempty := ⟨⟨0, Nat.succ_pos K⟩, by simp⟩
  obtain ⟨k, hkmem, hkeq⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin (K + 1) => B ^ k.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
  exact ⟨k.val, Nat.le_of_lt_succ k.isLt, hkeq, hkmem⟩

lemma inferredScale_dvd (B K : ℕ) (v : ℤ) : ((inferredScale B K v : ℕ) : ℤ) ∣ v := by
  obtain ⟨k, _, heq, hdvd⟩ := inferredScale_exists_pow B K v
  rw [heq]; exact hdvd

lemma pow_le_inferredScale (B K k : ℕ) (v : ℤ) (hk : k ≤ K) (hdvd : ((B ^ k : ℕ) : ℤ) ∣ v) :
    B ^ k ≤ inferredScale B K v := by
  unfold inferredScale
  have hmem : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (K + 1)) ∈
      Finset.univ.filter (fun j : Fin (K + 1) => ((B ^ j.val : ℕ) : ℤ) ∣ v) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdvd
  exact Finset.le_sup' (f := fun j : Fin (K + 1) => B ^ j.val) hmem

lemma inferredScale_le_pow (B K : ℕ) (hB : 1 ≤ B) (v : ℤ) :
    inferredScale B K v ≤ B ^ K := by
  obtain ⟨k, hk, heq, _⟩ := inferredScale_exists_pow B K v
  rw [heq]
  exact Nat.pow_le_pow_right hB hk

lemma inferredScale_zero (B K : ℕ) (hB : 1 ≤ B) : inferredScale B K 0 = B ^ K :=
  le_antisymm (inferredScale_le_pow B K hB 0) (pow_le_inferredScale B K K 0 le_rfl (dvd_zero _))

lemma inferredScale_pow (B K : ℕ) (hB : 1 ≤ B) : inferredScale B K ((B ^ K : ℕ) : ℤ) = B ^ K :=
  le_antisymm (inferredScale_le_pow B K hB _) (pow_le_inferredScale B K K _ le_rfl dvd_rfl)

lemma inferredScale_eq_one_of_not_dvd (B K : ℕ) (_hB : 2 ≤ B) (v : ℤ)
    (hnd : ¬ ((B : ℤ) ∣ v)) : inferredScale B K v = 1 := by
  obtain ⟨k, _, heq, hdvd⟩ := inferredScale_exists_pow B K v
  cases k with
  | zero => simpa using heq
  | succ m =>
    exfalso
    apply hnd
    have h1 : (B : ℤ) ∣ ((B ^ (m + 1) : ℕ) : ℤ) := by
      rw [pow_succ, Nat.cast_mul]
      exact dvd_mul_left _ _
    exact dvd_trans h1 hdvd

lemma inferredScale_one (B K : ℕ) (hB : 2 ≤ B) : inferredScale B K 1 = 1 := by
  apply inferredScale_eq_one_of_not_dvd B K hB 1
  intro hd
  have := Int.le_of_dvd (by norm_num) hd
  omega

lemma inferredScale_even_of_gt_one (B K : ℕ) (hBeven : Even B) (v : ℤ)
    (hgt : 1 < inferredScale B K v) : Even (inferredScale B K v) := by
  obtain ⟨k, _, heq, _⟩ := inferredScale_exists_pow B K v
  rw [heq] at hgt ⊢
  cases k with
  | zero => simp at hgt
  | succ m =>
    rw [pow_succ]
    exact hBeven.mul_left _

lemma inferredScale_mul_le_of_lt (B K : ℕ) (hB : 2 ≤ B) (x y : ℤ)
    (hlt : inferredScale B K x < inferredScale B K y) :
    B * inferredScale B K x ≤ inferredScale B K y := by
  obtain ⟨kx, _, hxeq, _⟩ := inferredScale_exists_pow B K x
  obtain ⟨ky, _, hyeq, _⟩ := inferredScale_exists_pow B K y
  rw [hxeq, hyeq] at hlt ⊢
  have hkl : kx < ky := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B) hge
    omega
  calc B * B ^ kx = B ^ (kx + 1) := by rw [pow_succ, mul_comm]
    _ ≤ B ^ ky := Nat.pow_le_pow_right (by omega) hkl

lemma simBK_refl (B K : ℕ) (a : ℤ) : simBK B K a a := rfl

lemma simBK_symm (B K : ℕ) {a b : ℤ} (h : simBK B K a b) : simBK B K b a := by
  unfold simBK at h ⊢
  rw [max_comm]
  exact h.symm

private lemma int_ediv_eq_div (a b : ℤ) : Int.ediv a b = a / b := rfl

private lemma ediv_two_mul_add_eq (m u : ℤ) (hu : 0 < u) :
    Int.ediv (2 * (m * u) + u) (2 * u) = m := by
  rw [int_ediv_eq_div]
  have h1 : 2 * (m * u) + u = u + (2 * u) * m := by ring
  rw [h1, Int.add_mul_ediv_left _ _ (by omega : (2 * u) ≠ 0)]
  have h2 : u / (2 * u) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  omega

private lemma ediv_two_add_eq_iff (x m u : ℤ) (hu : 0 < u) (heven : 2 ∣ u) :
    Int.ediv (2 * x + u) (2 * u) = m ↔
      m * u - Int.ediv u 2 ≤ x ∧ x ≤ m * u + Int.ediv u 2 - 1 := by
  simp only [int_ediv_eq_div]
  obtain ⟨h, rfl⟩ := heven
  have hpos : 0 < h := by omega
  have hdiv : (2 * h) / 2 = h := by omega
  rw [hdiv]
  have h4pos : (0 : ℤ) < 2 * (2 * h) := by omega
  constructor
  · intro heq
    have hrem := Int.mul_ediv_add_emod (2 * x + 2 * h) (2 * (2 * h))
    have hlo : 0 ≤ (2 * x + 2 * h) % (2 * (2 * h)) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * x + 2 * h) % (2 * (2 * h)) < 2 * (2 * h) := Int.emod_lt_of_pos _ h4pos
    rw [heq] at hrem
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hdecomp : 2 * x + 2 * h = (2 * (2 * h)) * m + (2 * x + 2 * h - (2 * (2 * h)) * m) := by
      ring
    have hr0 : 0 ≤ 2 * x + 2 * h - (2 * (2 * h)) * m := by linarith
    have hr1 : 2 * x + 2 * h - (2 * (2 * h)) * m < 2 * (2 * h) := by linarith
    have hq : (2 * x + 2 * h - (2 * (2 * h)) * m) / (2 * (2 * h)) = 0 :=
      Int.ediv_eq_zero_of_lt hr0 hr1
    rw [hdecomp, Int.mul_add_ediv_left _ _ (by omega : (2 * (2 * h)) ≠ 0), hq, add_zero]

lemma simBK_iff_interval_left (B K : ℕ) (hBeven : Even B) (a b : ℤ)
    (hle : inferredScale B K b ≤ inferredScale B K a)
    (hgt : 1 < inferredScale B K a) :
    simBK B K a b ↔
      a - ((inferredScale B K a / 2 : ℕ) : ℤ) ≤ b ∧
      b ≤ a + ((inferredScale B K a / 2 : ℕ) : ℤ) - 1 := by
  set u : ℕ := inferredScale B K a
  have hev : Even u := inferredScale_even_of_gt_one B K hBeven a hgt
  obtain ⟨m, hm⟩ := inferredScale_dvd B K a
  have humax : max (inferredScale B K a) (inferredScale B K b) = u := max_eq_left hle
  dsimp only [simBK]
  rw [humax]
  have hu2 : (2 : ℤ) ∣ (u : ℤ) := by
    obtain ⟨t, ht⟩ := hev
    exact ⟨t, by omega⟩
  have hupos : (0 : ℤ) < (u : ℤ) := by omega
  have hdiv2 : Int.ediv (u : ℤ) 2 = ((u / 2 : ℕ) : ℤ) := by rw [int_ediv_eq_div]; omega
  have ha_eq : a = m * (u : ℤ) := by rw [hm, mul_comm]
  rw [ha_eq, ediv_two_mul_add_eq m (u : ℤ) hupos]
  rw [eq_comm, ediv_two_add_eq_iff b m (u : ℤ) hupos hu2, hdiv2]

lemma simBK_iff_eq_of_scales_one (B K : ℕ) (a b : ℤ)
    (ha : inferredScale B K a = 1) (hb : inferredScale B K b = 1) :
    simBK B K a b ↔ a = b := by
  dsimp only [simBK]
  rw [ha, hb]
  simp only [max_self, Nat.cast_one, mul_one, int_ediv_eq_div]
  omega

/-! ### 2. Exact Transitivity Dichotomy and Zero Absorption (Theorem 11(1)–(2)) -/

private lemma simBK_two_one_iff (a b : ℤ) :
    simBK 2 1 a b ↔ Int.ediv (a + 1) 2 = Int.ediv (b + 1) 2 := by
  have hs : ∀ v : ℤ, inferredScale 2 1 v = if (2 : ℤ) ∣ v then 2 else 1 := by
    intro v
    split_ifs with hd
    · exact le_antisymm (inferredScale_le_pow 2 1 (by omega) v)
        (pow_le_inferredScale 2 1 1 v le_rfl (by simpa using hd))
    · exact inferredScale_eq_one_of_not_dvd 2 1 le_rfl v hd
  dsimp only [simBK]
  rw [hs a, hs b]
  simp only [int_ediv_eq_div]
  split_ifs with ha hb hb
  · obtain ⟨ma, rfl⟩ := ha
    obtain ⟨mb, rfl⟩ := hb
    have hmax : max (2 : ℕ) 2 = 2 := by decide
    rw [hmax]; norm_num; omega
  · obtain ⟨ma, rfl⟩ := ha
    have hmax : max (2 : ℕ) 1 = 2 := by decide
    rw [hmax]; norm_num; omega
  · obtain ⟨mb, rfl⟩ := hb
    have hmax : max (1 : ℕ) 2 = 2 := by decide
    rw [hmax]; norm_num; omega
  · have hmax : max (1 : ℕ) 1 = 1 := by decide
    rw [hmax]; norm_num; omega

private lemma not_dvd_half_sub_one (B K : ℕ) (hB : 2 ≤ B) (hBeven : Even B) (hK : 1 ≤ K)
    (hU : 6 ≤ B ^ K) : ¬ ((B : ℤ) ∣ (((B ^ K / 2 : ℕ) : ℤ) - 1)) := by
  intro hd
  obtain ⟨t, ht⟩ := hBeven
  have hB2 : B = 2 * t := by omega
  have ht1 : 1 ≤ t := by omega
  cases K with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- K = 1, U = B = 2 * t >= 6, so t >= 3 and B / 2 - 1 = t - 1 in (0, B)
      have hU1 : B ^ 1 = B := pow_one B
      rw [hU1] at hU hd
      have hlt : 0 < ((B / 2 : ℕ) : ℤ) - 1 := by omega
      have hle := Int.le_of_dvd hlt hd
      omega
    | succ m' =>
      -- K >= 2, so 4 | B^K, hence B^K / 2 is even, hence B^K / 2 - 1 is odd, contradicting even B | it
      have h4 : 4 ∣ B ^ (m' + 2) := by
        have h2 : 2 ∣ B := ⟨t, by omega⟩
        obtain ⟨c, hc⟩ := h2
        rw [show m' + 2 = (m' + 1) + 1 by omega, pow_succ, pow_succ]
        refine ⟨B ^ m' * c * c, ?_⟩
        rw [hc]; ring
      obtain ⟨q, hq⟩ := h4
      have h2d : (2 : ℤ) ∣ (((B ^ (m' + 2) / 2 : ℕ) : ℤ) - 1) :=
        dvd_trans ⟨t, by omega⟩ hd
      have : (B ^ (m' + 2) / 2 : ℕ) = 2 * q := by omega
      omega

private lemma not_dvd_three_half_sub_one (B K : ℕ) (hB : 4 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) :
    ¬ ((B : ℤ) ∣ ((3 * (B ^ K) / 2 - 1 : ℕ) : ℤ)) := by
  intro hd
  obtain ⟨t, ht⟩ := hBeven
  have ht2 : 2 ≤ t := by omega
  cases K with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [pow_one] at hd
      have hval : 3 * B / 2 - 1 = B + (t - 1) := by omega
      rw [hval] at hd
      have hsub : (B : ℤ) ∣ ((t - 1 : ℕ) : ℤ) := by
        have h1 : ((B + (t - 1) : ℕ) : ℤ) = (B : ℤ) + ((t - 1 : ℕ) : ℤ) := by omega
        rw [h1] at hd
        exact (Int.dvd_add_right dvd_rfl).mp hd
      have hpos : (0 : ℤ) < ((t - 1 : ℕ) : ℤ) := by omega
      have hle := Int.le_of_dvd hpos hsub
      omega
    | succ m' =>
      have h4 : 4 ∣ B ^ (m' + 2) := by
        rw [show m' + 2 = (m' + 1) + 1 by omega, pow_succ, pow_succ]
        refine ⟨B ^ m' * t * t, ?_⟩
        have hB2 : B = 2 * t := by omega
        rw [hB2]; ring
      obtain ⟨q, hq⟩ := h4
      have hqpos : 1 ≤ q := by
        have : 1 ≤ B ^ (m' + 2) := Nat.one_le_pow _ _ (by omega)
        omega
      have h2d : (2 : ℤ) ∣ ((3 * B ^ (m' + 2) / 2 - 1 : ℕ) : ℤ) :=
        dvd_trans ⟨t, by omega⟩ hd
      have : 3 * B ^ (m' + 2) / 2 - 1 = 6 * q - 1 := by omega
      omega

private lemma witness_ge4_props (B K : ℕ) (hB : 4 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) :
    let U := B ^ K
    let a : ℤ := ((U / 2 : ℕ) : ℤ)
    let b : ℤ := (U : ℤ)
    let c : ℤ := ((3 * U / 2 - 1 : ℕ) : ℤ)
    0 < a ∧ 0 < b ∧ 0 < c ∧
    simBK B K a b ∧ simBK B K b c ∧ ¬ simBK B K a c ∧
    (c : ℝ) / (a : ℝ) = 3 - 2 / (U : ℝ) := by
  intro U a b c
  have hU_ge : 4 ≤ U := by
    calc 4 ≤ B := hB
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ K := Nat.pow_le_pow_right (by omega) hK
  have hUeven : Even U := by
    cases K with
    | zero => omega
    | succ m => change Even (B ^ (m + 1)); rw [pow_succ]; exact hBeven.mul_left _
  obtain ⟨h, hU2⟩ := hUeven
  have ha_eq : a = (h : ℤ) := by dsimp [a]; omega
  have hb_eq : b = 2 * (h : ℤ) := by dsimp [b]; omega
  have hc_eq : c = 3 * (h : ℤ) - 1 := by dsimp [c]; omega
  have hh2 : 2 ≤ h := by omega
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hsb : inferredScale B K b = U := inferredScale_pow B K (by omega)
  have hsa_le : inferredScale B K a ≤ U := inferredScale_le_pow B K (by omega) a
  have hsc_eq : inferredScale B K c = 1 :=
    inferredScale_eq_one_of_not_dvd B K (by omega) c (not_dvd_three_half_sub_one B K hB hBeven hK)
  have hab : simBK B K a b := by
    apply simBK_symm
    rw [simBK_iff_interval_left B K hBeven b a (by rw [hsb]; exact hsa_le) (by rw [hsb]; omega)]
    rw [hsb]; omega
  have hbc : simBK B K b c := by
    rw [simBK_iff_interval_left B K hBeven b c (by rw [hsb, hsc_eq]; omega) (by rw [hsb]; omega)]
    rw [hsb]; omega
  have hnac : ¬ simBK B K a c := by
    intro hac
    have hsa_lt : inferredScale B K a < U := by
      by_contra hge
      have hsa_eq : inferredScale B K a = U := le_antisymm hsa_le (by omega)
      have hd := inferredScale_dvd B K a
      rw [hsa_eq] at hd
      have := Int.le_of_dvd ha_pos hd
      omega
    have hsa_bound : B * inferredScale B K a ≤ U := by
      have h1 := inferredScale_mul_le_of_lt B K (by omega) a b (by rw [hsb]; exact hsa_lt)
      rwa [hsb] at h1
    by_cases hsa1 : inferredScale B K a = 1
    · rw [simBK_iff_eq_of_scales_one B K a c hsa1 hsc_eq] at hac
      omega
    · have hsa_gt : 1 < inferredScale B K a := by
        have := inferredScale_pos B K a; omega
      rw [simBK_iff_interval_left B K hBeven a c (by rw [hsc_eq]; omega) hsa_gt] at hac
      have hle_u : inferredScale B K a ≤ h / 2 := by
        have h4 : 4 * inferredScale B K a ≤ U := (Nat.mul_le_mul_right _ hB).trans hsa_bound
        omega
      omega
  have hrat : (c : ℝ) / (a : ℝ) = 3 - 2 / (U : ℝ) := by
    have hU_ne : (U : ℝ) ≠ 0 := by positivity
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have hUa : (U : ℝ) = 2 * (a : ℝ) := by
      have : (U : ℤ) = 2 * a := by omega
      exact_mod_cast this
    have hc_r : (c : ℝ) = 3 * (a : ℝ) - 1 := by
      have : c = 3 * a - 1 := by omega
      exact_mod_cast this
    rw [hc_r, hUa]
    field_simp
  exact ⟨ha_pos, hb_pos, hc_pos, hab, hbc, hnac, hrat⟩

private lemma witness_two_ge2_props (K : ℕ) (hK : 2 ≤ K) :
    simBK 2 K 1 2 ∧ simBK 2 K 2 4 ∧ ¬ simBK 2 K 1 4 := by
  have hs1 : inferredScale 2 K 1 = 1 := inferredScale_one 2 K le_rfl
  have hs2 : inferredScale 2 K 2 = 2 := by
    apply le_antisymm
    · obtain ⟨k, _, heq, hdvd⟩ := inferredScale_exists_pow 2 K 2
      rw [heq]
      have := Int.le_of_dvd (by norm_num) hdvd
      exact_mod_cast this
    · exact pow_le_inferredScale 2 K 1 2 (by omega) (by norm_num)
  have hs4 : inferredScale 2 K 4 = 4 := by
    apply le_antisymm
    · obtain ⟨k, _, heq, hdvd⟩ := inferredScale_exists_pow 2 K 4
      rw [heq]
      have := Int.le_of_dvd (by norm_num) hdvd
      exact_mod_cast this
    · exact pow_le_inferredScale 2 K 2 4 hK (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold simBK; rw [hs1, hs2]; decide
  · unfold simBK; rw [hs2, hs4]; decide
  · unfold simBK; rw [hs1, hs4]; decide

/-! ### 3. Positive 2-Step Drift Upper Bounds (Theorem 11(3)) -/

private lemma step_le_two_mul_of_B_eq_two (K : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (hxy : simBK 2 K x y) : y ≤ 2 * x := by
  by_cases hle : inferredScale 2 K y ≤ inferredScale 2 K x
  · by_cases hx1 : inferredScale 2 K x = 1
    · have hy1 : inferredScale 2 K y = 1 := by
        have := inferredScale_pos 2 K y; omega
      rw [simBK_iff_eq_of_scales_one 2 K x y hx1 hy1] at hxy
      omega
    · have hxgt : 1 < inferredScale 2 K x := by
        have := inferredScale_pos 2 K x; omega
      rw [simBK_iff_interval_left 2 K even_two x y hle hxgt] at hxy
      have hux : ((inferredScale 2 K x : ℕ) : ℤ) ≤ x :=
        Int.le_of_dvd hx (inferredScale_dvd 2 K x)
      omega
  · push Not at hle
    have hygt : 1 < inferredScale 2 K y := by
      have := inferredScale_pos 2 K x; omega
    have hyx := simBK_symm 2 K hxy
    rw [simBK_iff_interval_left 2 K even_two y x (le_of_lt hle) hygt] at hyx
    have huy : ((inferredScale 2 K y : ℕ) : ℤ) ≤ y :=
      Int.le_of_dvd hy (inferredScale_dvd 2 K y)
    have h2y : 2 ∣ inferredScale 2 K y := by
      obtain ⟨t, ht⟩ := inferredScale_even_of_gt_one 2 K even_two y hygt
      exact ⟨t, by omega⟩
    omega

private lemma drift_upper_ge4 (B K : ℕ) (hB : 4 ≤ B) (hBeven : Even B) (hK : 1 ≤ K)
    (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hab : simBK B K a b) (hbc : simBK B K b c) :
    (c : ℝ) / (a : ℝ) ≤ 3 - 2 / ((B ^ K : ℕ) : ℝ) := by
  set U : ℕ := B ^ K
  have hU_ge : 4 ≤ U := by
    calc 4 ≤ B := hB
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ K := Nat.pow_le_pow_right (by omega) hK
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by positivity
  -- Suffices to show integer cross-multiplied inequality: c * U ≤ a * (3 * U - 2)
  suffices hint : c * (U : ℤ) ≤ a * (3 * (U : ℤ) - 2) by
    have hreal : (c : ℝ) * (U : ℝ) ≤ (a : ℝ) * (3 * (U : ℝ) - 2) := by exact_mod_cast hint
    rw [div_le_iff₀ ha_rpos]
    have hsub : (3 - 2 / (U : ℝ)) * (a : ℝ) = ((a : ℝ) * (3 * (U : ℝ) - 2)) / (U : ℝ) := by
      field_simp
    rw [hsub, le_div_iff₀ hU_pos]
    exact hreal
  -- Trivial if c ≤ a
  by_cases hca : c ≤ a
  · have h1 : c * (U : ℤ) ≤ a * (U : ℤ) := mul_le_mul_of_nonneg_right hca (by omega)
    have h2 : (U : ℤ) ≤ 3 * (U : ℤ) - 2 := by omega
    have h3 : a * (U : ℤ) ≤ a * (3 * (U : ℤ) - 2) := mul_le_mul_of_nonneg_left h2 (by omega)
    linarith
  push Not at hca
  set sa := inferredScale B K a
  set sb := inferredScale B K b
  set sc := inferredScale B K c
  have hsa_pos : 1 ≤ sa := inferredScale_pos B K a
  have hsb_pos : 1 ≤ sb := inferredScale_pos B K b
  have hsc_pos : 1 ≤ sc := inferredScale_pos B K c
  have hsa_leU : sa ≤ U := inferredScale_le_pow B K (by omega) a
  have hsb_leU : sb ≤ U := inferredScale_le_pow B K (by omega) b
  have hsc_leU : sc ≤ U := inferredScale_le_pow B K (by omega) c
  have hhalf_eq : ∀ v : ℤ, 1 < inferredScale B K v →
      2 * (inferredScale B K v / 2) = inferredScale B K v := by
    intro v hv
    obtain ⟨t, ht⟩ := inferredScale_even_of_gt_one B K hBeven v hv
    omega
  -- Exhaust the four scale orderings of (sa, sb, sc)
  by_cases h1 : sa ≤ sb ∧ sc ≤ sb
  · -- Case 1: sb ≥ max(sa, sc)
    by_cases hsb1 : sb = 1
    · have hsa1 : sa = 1 := by omega
      have hsc1 : sc = 1 := by omega
      have h_ab : a = b := (simBK_iff_eq_of_scales_one B K a b hsa1 hsb1).mp hab
      have h_bc : b = c := (simBK_iff_eq_of_scales_one B K b c hsb1 hsc1).mp hbc
      omega
    · have hsb_gt : 1 < sb := by omega
      have h2sb : 2 * ((sb / 2 : ℕ) : ℤ) = (sb : ℤ) := by exact_mod_cast hhalf_eq b hsb_gt
      have hba := (simBK_iff_interval_left B K hBeven b a h1.1 hsb_gt).mp (simBK_symm B K hab)
      have hbc' := (simBK_iff_interval_left B K hBeven b c h1.2 hsb_gt).mp hbc
      obtain ⟨m, hm⟩ := inferredScale_dvd B K b
      have hm' : b = (sb : ℤ) * m := hm
      have hm1 : 1 ≤ m := by
        by_contra hlt; push Not at hlt
        have : (sb : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        linarith
      have h2a : (2 * m - 1) * (sb : ℤ) ≤ 2 * a := by
        have hba1 : b - ((sb / 2 : ℕ) : ℤ) ≤ a := hba.1
        linarith
      have h2c : 2 * c ≤ (2 * m + 1) * (sb : ℤ) - 2 := by
        have hbc2 : c ≤ b + ((sb / 2 : ℕ) : ℤ) - 1 := hbc'.2
        linarith
      have hkey : ((2 * m + 1) * (sb : ℤ) - 2) * (U : ℤ) ≤
          (2 * m - 1) * (sb : ℤ) * (3 * (U : ℤ) - 2) := by
        have hsbU : (sb : ℤ) ≤ (U : ℤ) := by exact_mod_cast hsb_leU
        have hsb_posZ : (0 : ℤ) < (sb : ℤ) := by omega
        have hU4Z : (4 : ℤ) ≤ (U : ℤ) := by omega
        by_cases hm_eq : m = 1
        · subst hm_eq; linarith
        · have hm2 : 2 ≤ m := by omega
          have hterm1 : 4 * (m - 1) * (sb : ℤ) * 4 ≤ 4 * (m - 1) * (sb : ℤ) * (U : ℤ) := by
            have hnn : 0 ≤ 4 * (m - 1) * (sb : ℤ) := mul_nonneg (by omega) (by omega)
            exact mul_le_mul_of_nonneg_left hU4Z hnn
          have hterm2 : 2 * (2 * m - 1) * (sb : ℤ) ≤ 4 * (m - 1) * (sb : ℤ) * 4 := by
            have : (12 * m - 14) * (sb : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
            linarith
          have hdiff : (2 * m - 1) * (sb : ℤ) * (3 * (U : ℤ) - 2) -
              ((2 * m + 1) * (sb : ℤ) - 2) * (U : ℤ) =
              4 * (m - 1) * (sb : ℤ) * (U : ℤ) - 2 * (2 * m - 1) * (sb : ℤ) + 2 * (U : ℤ) := by
            ring
          linarith
      have h1' : 2 * c * (U : ℤ) ≤ ((2 * m + 1) * (sb : ℤ) - 2) * (U : ℤ) :=
        mul_le_mul_of_nonneg_right h2c (by omega)
      have h2' : (2 * m - 1) * (sb : ℤ) * (3 * (U : ℤ) - 2) ≤ 2 * a * (3 * (U : ℤ) - 2) :=
        mul_le_mul_of_nonneg_right h2a (by omega)
      linarith
  · by_cases h2 : sb < sa ∧ sc ≤ sb
    · -- Case 2: sa > sb ≥ sc
      have hsa_gt : 1 < sa := by omega
      have h2sa : 2 * ((sa / 2 : ℕ) : ℤ) = (sa : ℤ) := by exact_mod_cast hhalf_eq a hsa_gt
      have hab' := (simBK_iff_interval_left B K hBeven a b (le_of_lt h2.1) hsa_gt).mp hab
      have hBsb : B * sb ≤ sa := inferredScale_mul_le_of_lt B K (by omega) b a h2.1
      have hca_le : (sa : ℤ) ≤ a := Int.le_of_dvd ha (inferredScale_dvd B K a)
      have hcb_diff : c ≤ b + ((sb / 2 : ℕ) : ℤ) := by
        by_cases hsb1 : sb = 1
        · have hsc1 : sc = 1 := by omega
          have heq := (simBK_iff_eq_of_scales_one B K b c hsb1 hsc1).mp hbc
          omega
        · have hsb_gt : 1 < sb := by omega
          have hbc' := (simBK_iff_interval_left B K hBeven b c h2.2 hsb_gt).mp hbc
          omega
      have h4sb : 4 * (sb : ℤ) ≤ (sa : ℤ) := by
        have : 4 * sb ≤ sa := (Nat.mul_le_mul_right sb hB).trans hBsb
        exact_mod_cast this
      have h2sb_le : 2 * ((sb / 2 : ℕ) : ℤ) ≤ (sb : ℤ) := by omega
      have h8c : 8 * c ≤ 13 * a := by linarith [hab'.2]
      have hU4Z : (4 : ℤ) ≤ (U : ℤ) := by omega
      have h20 : 20 * (U : ℤ) ≤ 8 * (3 * (U : ℤ) - 2) := by omega
      have hmul1 : 8 * c * (U : ℤ) ≤ 13 * a * (U : ℤ) :=
        mul_le_mul_of_nonneg_right h8c (by omega)
      have hmul2 : 13 * a * (U : ℤ) ≤ 8 * a * (3 * (U : ℤ) - 2) := by
        have : 13 * (U : ℤ) ≤ 8 * (3 * (U : ℤ) - 2) := by omega
        have := mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ a)
        linarith
      linarith
    · by_cases h3 : sb < sc ∧ sa ≤ sb
      · -- Case 3: sc > sb ≥ sa
        have hsc_gt : 1 < sc := by omega
        have h2sc : 2 * ((sc / 2 : ℕ) : ℤ) = (sc : ℤ) := by exact_mod_cast hhalf_eq c hsc_gt
        have hcb' := (simBK_iff_interval_left B K hBeven c b (le_of_lt h3.1) hsc_gt).mp
          (simBK_symm B K hbc)
        have hBsb : B * sb ≤ sc := inferredScale_mul_le_of_lt B K (by omega) b c h3.1
        obtain ⟨m2, hm2⟩ := inferredScale_dvd B K c
        have hm2' : c = (sc : ℤ) * m2 := hm2
        have hm2_1 : 1 ≤ m2 := by
          by_contra hlt; push Not at hlt
          have : (sc : ℤ) * m2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          linarith
        by_cases hsb1 : sb = 1
        · have hsa1 : sa = 1 := by omega
          have heq := (simBK_iff_eq_of_scales_one B K a b hsa1 hsb1).mp hab
          have h2a : (2 * m2 - 1) * (sc : ℤ) ≤ 2 * a := by linarith [hcb'.1]
          have hc2a : c ≤ 2 * a := by
            have : (sc : ℤ) * m2 ≤ (2 * m2 - 1) * (sc : ℤ) := by
              have : (m2 - 1) * (sc : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
              linarith
            linarith
          have hU2 : 2 * (U : ℤ) ≤ 3 * (U : ℤ) - 2 := by omega
          have h1' : c * (U : ℤ) ≤ 2 * a * (U : ℤ) := mul_le_mul_of_nonneg_right hc2a (by omega)
          have h2' : 2 * a * (U : ℤ) ≤ a * (3 * (U : ℤ) - 2) := by
            have := mul_le_mul_of_nonneg_left hU2 (by omega : (0 : ℤ) ≤ a)
            linarith
          linarith
        · have hsb_gt : 1 < sb := by omega
          have h2sb : 2 * ((sb / 2 : ℕ) : ℤ) = (sb : ℤ) := by exact_mod_cast hhalf_eq b hsb_gt
          have hba' := (simBK_iff_interval_left B K hBeven b a h3.2 hsb_gt).mp
            (simBK_symm B K hab)
          have hsb_geB : B ≤ sb := by
            have := inferredScale_mul_le_of_lt B K (by omega) 1 b
            rw [inferredScale_one B K (by omega)] at this
            have := this hsb_gt
            omega
          have hU_ge16 : 16 ≤ U := by
            have h16 : 16 ≤ B * sb := by
              calc 16 = 4 * 4 := by norm_num
                _ ≤ B * sb := Nat.mul_le_mul hB (hB.trans hsb_geB)
            exact h16.trans (hBsb.trans hsc_leU)
          have h4sb : 4 * (sb : ℤ) ≤ (sc : ℤ) := by
            have : 4 * sb ≤ sc := (Nat.mul_le_mul_right sb hB).trans hBsb
            exact_mod_cast this
          have h8a : (8 * m2 - 5) * (sc : ℤ) ≤ 8 * a := by linarith [hcb'.1, hba'.1]
          have h3c8a : 3 * c ≤ 8 * a := by
            have : (5 * m2 - 5) * (sc : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
            linarith
          have h1' : 3 * c * (U : ℤ) ≤ 8 * a * (U : ℤ) :=
            mul_le_mul_of_nonneg_right h3c8a (by omega)
          have h2' : 8 * a * (U : ℤ) ≤ 3 * a * (3 * (U : ℤ) - 2) := by
            have : 8 * (U : ℤ) ≤ 3 * (3 * (U : ℤ) - 2) := by omega
            have := mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ a)
            linarith
          linarith
      · -- Case 4: sb < sa and sb < sc
        have hba_lt : sb < sa := by omega
        have hbc_lt : sb < sc := by omega
        have hsa_gt : 1 < sa := by omega
        have hsc_gt : 1 < sc := by omega
        have h2sa : 2 * ((sa / 2 : ℕ) : ℤ) = (sa : ℤ) := by exact_mod_cast hhalf_eq a hsa_gt
        have h2sc : 2 * ((sc / 2 : ℕ) : ℤ) = (sc : ℤ) := by exact_mod_cast hhalf_eq c hsc_gt
        have hab' := (simBK_iff_interval_left B K hBeven a b (le_of_lt hba_lt) hsa_gt).mp hab
        have hcb' := (simBK_iff_interval_left B K hBeven c b (le_of_lt hbc_lt) hsc_gt).mp
          (simBK_symm B K hbc)
        obtain ⟨m1, hm1⟩ := inferredScale_dvd B K a
        obtain ⟨m2, hm2⟩ := inferredScale_dvd B K c
        have hm1' : a = (sa : ℤ) * m1 := hm1
        have hm2' : c = (sc : ℤ) * m2 := hm2
        have hm1_1 : 1 ≤ m1 := by
          by_contra hlt; push Not at hlt
          have : (sa : ℤ) * m1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          linarith
        have hm2_1 : 1 ≤ m2 := by
          by_contra hlt; push Not at hlt
          have : (sc : ℤ) * m2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          linarith
        rcases lt_trichotomy sa sc with hlt | heq | hgt
        · -- sc ≥ B * sa ≥ 4 * sa
          have hBsa : B * sa ≤ sc := inferredScale_mul_le_of_lt B K (by omega) a c hlt
          have h4sa : 4 * (sa : ℤ) ≤ (sc : ℤ) := by
            have : 4 * sa ≤ sc := (Nat.mul_le_mul_right sa hB).trans hBsa
            exact_mod_cast this
          have hchain : (2 * m2 - 1) * (sc : ℤ) ≤ (2 * m1 + 1) * (sa : ℤ) - 2 := by
            linarith [hcb'.1, hab'.2]
          have hsc_le : (sc : ℤ) ≤ (2 * m2 - 1) * (sc : ℤ) := by
            have : (2 * m2 - 2) * (sc : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
            linarith
          have hm1_2 : 2 ≤ m1 := by
            by_contra hlt1
            have hm1eq : m1 = 1 := by omega
            subst hm1eq; linarith
          have h2c : 2 * c ≤ 2 * (2 * m2 - 1) * (sc : ℤ) := by
            have : (2 * m2 - 2) * (sc : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
            linarith
          have h2c5a : 2 * c ≤ 5 * a := by
            have : (m1 - 2) * (sa : ℤ) ≥ 0 := mul_nonneg (by omega) (by omega)
            linarith
          have h1' : 2 * c * (U : ℤ) ≤ 5 * a * (U : ℤ) :=
            mul_le_mul_of_nonneg_right h2c5a (by omega)
          have h2' : 5 * a * (U : ℤ) ≤ 2 * a * (3 * (U : ℤ) - 2) := by
            have : 5 * (U : ℤ) ≤ 2 * (3 * (U : ℤ) - 2) := by omega
            have := mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ a)
            linarith
          linarith
        · -- sa = sc: disjoint cells unless m1 = m2, contradicting a < c!
          have heqZ : (sa : ℤ) = (sc : ℤ) := by exact_mod_cast heq
          have hm2'' : c = (sa : ℤ) * m2 := by rw [hm2', ← heqZ]
          have hlo : 2 * c - (sa : ℤ) ≤ 2 * b := by linarith [hcb'.1]
          have hhi : 2 * b ≤ 2 * a + (sa : ℤ) - 2 := by linarith [hab'.2]
          have hdiff : (m2 - m1) * (sa : ℤ) < (sa : ℤ) := by linarith
          have hpos : 0 < (m2 - m1) * (sa : ℤ) := by linarith
          have hm12 : 1 ≤ m2 - m1 := by
            by_contra hle; push Not at hle
            have : (m2 - m1) * (sa : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            linarith
          have : (sa : ℤ) ≤ (m2 - m1) * (sa : ℤ) := by
            have := mul_le_mul_of_nonneg_right hm12 (by omega : (0 : ℤ) ≤ (sa : ℤ))
            linarith
          linarith
        · -- sa ≥ B * sc ≥ 4 * sc: c ≤ b + sc/2 ≤ a + sa/2 + sc/2 ≤ 2a
          have hBsc : B * sc ≤ sa := inferredScale_mul_le_of_lt B K (by omega) c a hgt
          have h4sc : 4 * (sc : ℤ) ≤ (sa : ℤ) := by
            have : 4 * sc ≤ sa := (Nat.mul_le_mul_right sc hB).trans hBsc
            exact_mod_cast this
          have hsa_le_a : (sa : ℤ) ≤ a := by
            have := mul_le_mul_of_nonneg_left hm1_1 (by omega : (0 : ℤ) ≤ (sa : ℤ))
            linarith
          have hc2a : c ≤ 2 * a := by linarith [hcb'.1, hab'.2]
          have h1' : c * (U : ℤ) ≤ 2 * a * (U : ℤ) :=
            mul_le_mul_of_nonneg_right hc2a (by omega)
          have h2' : 2 * a * (U : ℤ) ≤ a * (3 * (U : ℤ) - 2) := by
            have : 2 * (U : ℤ) ≤ 3 * (U : ℤ) - 2 := by omega
            have := mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ a)
            linarith
          linarith

/-! ### 4. Proof of Compared Theorem 11 -/

/-- Theorem 11 (Exact Multi-Scale Tolerance-Graph Transitivity Dichotomy, Zero Absorption, and
Maximum 2-Step Positive Drift). -/
theorem multiscale_tolerance_transitivity_and_drift
    (B K : ℕ) (hB : 2 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) :
    ((∀ a : ℤ, simBK B K a a) ∧
      (∀ a b : ℤ, simBK B K a b → simBK B K b a) ∧
      ((∀ a b c : ℤ, simBK B K a b → simBK B K b c → simBK B K a c) ↔ (B = 2 ∧ K = 1)) ∧
      (B = 2 ∧ K = 1 → ∀ a b : ℤ, simBK B K a b ↔ Int.ediv (a + 1) 2 = Int.ediv (b + 1) 2)) ∧
    ((∀ x : ℤ, simBK B K 0 x ↔
        -(((B ^ K / 2 : ℕ) : ℤ)) ≤ x ∧ x ≤ (((B ^ K / 2 : ℕ) : ℤ) - 1)) ∧
      (6 ≤ B ^ K →
        simBK B K 1 0 ∧
        simBK B K 0 (((B ^ K / 2 : ℕ) : ℤ) - 1) ∧
        ¬ simBK B K 1 (((B ^ K / 2 : ℕ) : ℤ) - 1) ∧
        (2 : ℝ) ≤ ((((B ^ K / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ))) ∧
    ((∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → simBK B K a b → simBK B K b c →
        (c : ℝ) / (a : ℝ) ≤ maxPosDrift B K) ∧
      (sSup {r : ℝ | ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        simBK B K a b ∧ simBK B K b c ∧ r = (c : ℝ) / (a : ℝ)} = maxPosDrift B K) ∧
      (4 ≤ B →
        let U := B ^ K
        let a : ℤ := ((U / 2 : ℕ) : ℤ)
        let b : ℤ := (U : ℤ)
        let c : ℤ := ((3 * U / 2 - 1 : ℕ) : ℤ)
        0 < a ∧ 0 < b ∧ 0 < c ∧
        simBK B K a b ∧ simBK B K b c ∧ ¬ simBK B K a c ∧
        (c : ℝ) / (a : ℝ) = 3 - 2 / (U : ℝ)) ∧
      (B = 2 ∧ 2 ≤ K →
        simBK B K 1 2 ∧ simBK B K 2 4 ∧ ¬ simBK B K 1 4 ∧ (4 : ℝ) / 1 = 4) ∧
      (B = 2 ∧ K = 1 →
        simBK B K 1 2 ∧ simBK B K 2 2 ∧ (2 : ℝ) / 1 = 2)) := by
  have hBeven_cases : B = 2 ∨ 4 ≤ B := by
    obtain ⟨t, ht⟩ := hBeven; omega
  have htrans_iff : (∀ a b c : ℤ, simBK B K a b → simBK B K b c → simBK B K a c) ↔
      (B = 2 ∧ K = 1) := by
    constructor
    · intro htr
      rcases hBeven_cases with rfl | hB4
      · refine ⟨rfl, ?_⟩
        by_contra hK1
        have hK2 : 2 ≤ K := by omega
        obtain ⟨h12, h24, hn14⟩ := witness_two_ge2_props K hK2
        exact hn14 (htr 1 2 4 h12 h24)
      · exfalso
        obtain ⟨_, _, _, hab, hbc, hnac, _⟩ := witness_ge4_props B K hB4 hBeven hK
        exact hnac (htr _ _ _ hab hbc)
    · rintro ⟨rfl, rfl⟩ a b c hab hbc
      rw [simBK_two_one_iff] at hab hbc ⊢
      exact hab.trans hbc
  have hzero_iff : ∀ x : ℤ, simBK B K 0 x ↔
      -(((B ^ K / 2 : ℕ) : ℤ)) ≤ x ∧ x ≤ (((B ^ K / 2 : ℕ) : ℤ) - 1) := by
    intro x
    have hUgt : 1 < B ^ K := by
      calc 1 < 2 := by omega
        _ ≤ B := hB
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ K := Nat.pow_le_pow_right (by omega) hK
    have hs0 : inferredScale B K 0 = B ^ K := inferredScale_zero B K (by omega)
    have hle : inferredScale B K x ≤ inferredScale B K 0 := by
      rw [hs0]; exact inferredScale_le_pow B K (by omega) x
    rw [simBK_iff_interval_left B K hBeven 0 x hle (by rw [hs0]; exact hUgt), hs0]
    omega
  have hupper : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → simBK B K a b → simBK B K b c →
      (c : ℝ) / (a : ℝ) ≤ maxPosDrift B K := by
    intro a b c ha hb hc hab hbc
    rcases hBeven_cases with rfl | hB4
    · by_cases hK2 : 2 ≤ K
      · have hmd : maxPosDrift 2 K = 4 := by simp [maxPosDrift, hK2]
        rw [hmd]
        have h1 := step_le_two_mul_of_B_eq_two K a b ha hb hab
        have h2 := step_le_two_mul_of_B_eq_two K b c hb hc hbc
        have ha_r : (0 : ℝ) < (a : ℝ) := by positivity
        rw [div_le_iff₀ ha_r]
        have : c ≤ 4 * a := by omega
        exact_mod_cast this
      · have hK1 : K = 1 := by omega
        subst hK1
        have hmd : maxPosDrift 2 1 = 2 := by simp [maxPosDrift]
        rw [hmd]
        have hac : simBK 2 1 a c := (htrans_iff.mpr ⟨rfl, rfl⟩) a b c hab hbc
        have h1 := step_le_two_mul_of_B_eq_two 1 a c ha hc hac
        have ha_r : (0 : ℝ) < (a : ℝ) := by positivity
        rw [div_le_iff₀ ha_r]
        exact_mod_cast h1
    · have hmd : maxPosDrift B K = 3 - 2 / ((B ^ K : ℕ) : ℝ) := by simp [maxPosDrift, hB4]
      rw [hmd]
      exact drift_upper_ge4 B K hB4 hBeven hK a b c ha hb hc hab hbc
  have h21_wit : B = 2 ∧ K = 1 → simBK B K 1 2 ∧ simBK B K 2 2 ∧ (2 : ℝ) / 1 = 2 := by
    rintro ⟨rfl, rfl⟩
    refine ⟨(simBK_two_one_iff 1 2).mpr (by decide), simBK_refl 2 1 2, by norm_num⟩
  have hsup : sSup {r : ℝ | ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      simBK B K a b ∧ simBK B K b c ∧ r = (c : ℝ) / (a : ℝ)} = maxPosDrift B K := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨1, 1, 1, 1, by omega, by omega, by omega, simBK_refl B K 1, simBK_refl B K 1,
          by norm_num⟩
      · rintro r ⟨a, b, c, ha, hb, hc, hab, hbc, rfl⟩
        exact hupper a b c ha hb hc hab hbc
    · have hbdd : BddAbove {r : ℝ | ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
          simBK B K a b ∧ simBK B K b c ∧ r = (c : ℝ) / (a : ℝ)} :=
        ⟨maxPosDrift B K, fun r ⟨a, b, c, ha, hb, hc, hab, hbc, hr⟩ =>
          hr ▸ hupper a b c ha hb hc hab hbc⟩
      apply le_csSup hbdd
      rcases hBeven_cases with rfl | hB4
      · by_cases hK2 : 2 ≤ K
        · have hmd : maxPosDrift 2 K = 4 := by simp [maxPosDrift, hK2]
          rw [hmd]
          obtain ⟨h12, h24, _⟩ := witness_two_ge2_props K hK2
          exact ⟨1, 2, 4, by omega, by omega, by omega, h12, h24, by norm_num⟩
        · have hK1 : K = 1 := by omega
          subst hK1
          have hmd : maxPosDrift 2 1 = 2 := by simp [maxPosDrift]
          rw [hmd]
          obtain ⟨h12, h22, _⟩ := h21_wit ⟨rfl, rfl⟩
          exact ⟨1, 2, 2, by omega, by omega, by omega, h12, h22, by norm_num⟩
      · have hmd : maxPosDrift B K = 3 - 2 / ((B ^ K : ℕ) : ℝ) := by simp [maxPosDrift, hB4]
        rw [hmd]
        obtain ⟨ha, hb, hc, hab, hbc, _, hrat⟩ := witness_ge4_props B K hB4 hBeven hK
        exact ⟨_, _, _, ha, hb, hc, hab, hbc, hrat.symm⟩
  refine ⟨⟨simBK_refl B K, fun a b => simBK_symm B K, htrans_iff, ?_⟩,
    ⟨hzero_iff, ?_⟩,
    ⟨hupper, hsup, fun hB4 => witness_ge4_props B K hB4 hBeven hK, ?_, h21_wit⟩⟩
  · rintro ⟨rfl, rfl⟩; exact simBK_two_one_iff
  · intro hU6
    have h10 : simBK B K 1 0 := simBK_symm B K ((hzero_iff 1).mpr (by omega))
    have h0c : simBK B K 0 (((B ^ K / 2 : ℕ) : ℤ) - 1) := (hzero_iff _).mpr (by omega)
    have hn1c : ¬ simBK B K 1 (((B ^ K / 2 : ℕ) : ℤ) - 1) := by
      have hs1 := inferredScale_one B K hB
      have hsc := inferredScale_eq_one_of_not_dvd B K hB _
        (not_dvd_half_sub_one B K hB hBeven hK hU6)
      rw [simBK_iff_eq_of_scales_one B K _ _ hs1 hsc]
      omega
    have hrat : (2 : ℝ) ≤ ((((B ^ K / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ) := by
      rw [div_one]
      have : (2 : ℤ) ≤ ((B ^ K / 2 : ℕ) : ℤ) - 1 := by omega
      exact_mod_cast this
    exact ⟨h10, h0c, hn1c, hrat⟩
  · rintro ⟨rfl, hK2⟩
    obtain ⟨h12, h24, hn14⟩ := witness_two_ge2_props K hK2
    exact ⟨h12, h24, hn14, by norm_num⟩

/-! ### 5. Greedy Clique Partitioning and Cluster-Graph Characterization (Theorem 12) -/

private lemma greedyInsert_exists_superset {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (blocks : List (Finset L)) (t : L)
    (C : Finset L) (hC : C ∈ blocks) :
    ∃ D ∈ greedyInsert adj blocks t, C ⊆ D := by
  induction blocks with
  | nil => simp at hC
  | cons B rest ih =>
    simp only [greedyInsert]
    simp only [List.mem_cons] at hC
    split_ifs with hadj
    · rcases hC with rfl | hrest
      · exact ⟨insert t C, List.mem_cons_self, Finset.subset_insert t C⟩
      · exact ⟨C, List.mem_cons_of_mem _ hrest, Finset.Subset.rfl⟩
    · rcases hC with rfl | hrest
      · exact ⟨C, List.mem_cons_self, Finset.Subset.rfl⟩
      · obtain ⟨D, hD, hsub⟩ := ih hrest
        exact ⟨D, List.mem_cons_of_mem _ hD, hsub⟩

private lemma foldl_greedyInsert_exists_superset {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (τ : List L) (blocks : List (Finset L))
    (C : Finset L) (hC : C ∈ blocks) :
    ∃ D ∈ τ.foldl (greedyInsert adj) blocks, C ⊆ D := by
  induction τ generalizing blocks C with
  | nil => exact ⟨C, hC, Finset.Subset.rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨C', hC', hsub1⟩ := greedyInsert_exists_superset adj blocks x C hC
    obtain ⟨D, hD, hsub2⟩ := ih (greedyInsert adj blocks x) C' hC'
    exact ⟨D, hD, hsub1.trans hsub2⟩

private lemma greedyInsert_isClique {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (hsym : ∀ x y, adj x y → adj y x)
    (blocks : List (Finset L)) (t : L)
    (hcliq : ∀ C ∈ blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) :
    ∀ C ∈ greedyInsert adj blocks t, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y := by
  induction blocks with
  | nil =>
    intro C hC x hx y hy hne
    simp only [greedyInsert, List.mem_singleton] at hC
    subst hC
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | cons B rest ih =>
    intro C hC x hx y hy hne
    simp only [greedyInsert] at hC
    split_ifs at hC with hadj
    · simp only [List.mem_cons] at hC
      rcases hC with rfl | hrest
      · simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
        · exact absurd rfl hne
        · exact hadj y hyB
        · exact hsym _ _ (hadj x hxB)
        · exact hcliq B List.mem_cons_self x hxB y hyB hne
      · exact hcliq C (List.mem_cons_of_mem _ hrest) x hx y hy hne
    · simp only [List.mem_cons] at hC
      rcases hC with rfl | hrest
      · exact hcliq C List.mem_cons_self x hx y hy hne
      · exact ih (fun D hD => hcliq D (List.mem_cons_of_mem _ hD)) C hrest x hx y hy hne

private lemma foldl_greedyInsert_isClique {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (hsym : ∀ x y, adj x y → adj y x)
    (τ : List L) (blocks : List (Finset L))
    (hcliq : ∀ C ∈ blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) :
    ∀ C ∈ τ.foldl (greedyInsert adj) blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y := by
  induction τ generalizing blocks with
  | nil => exact hcliq
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (greedyInsert_isClique adj hsym blocks x hcliq)

private lemma greedyInsert_mem_union {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (blocks : List (Finset L)) (t : L) (x : L) :
    (∃ C ∈ greedyInsert adj blocks t, x ∈ C) ↔ x = t ∨ ∃ C ∈ blocks, x ∈ C := by
  induction blocks with
  | nil => simp [greedyInsert]
  | cons B rest ih =>
    simp only [greedyInsert]
    split_ifs with hadj
    · constructor
      · rintro ⟨C, hC, hxC⟩
        simp only [List.mem_cons] at hC
        rcases hC with rfl | hrest
        · simp only [Finset.mem_insert] at hxC
          rcases hxC with rfl | hxB
          · exact Or.inl rfl
          · exact Or.inr ⟨B, List.mem_cons_self, hxB⟩
        · exact Or.inr ⟨C, List.mem_cons_of_mem _ hrest, hxC⟩
      · rintro (rfl | ⟨C, hC, hxC⟩)
        · exact ⟨insert x B, List.mem_cons_self, Finset.mem_insert_self _ _⟩
        · simp only [List.mem_cons] at hC
          rcases hC with rfl | hrest
          · exact ⟨insert t C, List.mem_cons_self, Finset.mem_insert_of_mem hxC⟩
          · exact ⟨C, List.mem_cons_of_mem _ hrest, hxC⟩
    · constructor
      · rintro ⟨C, hC, hxC⟩
        simp only [List.mem_cons] at hC
        rcases hC with rfl | hrest
        · exact Or.inr ⟨C, List.mem_cons_self, hxC⟩
        · rcases ih.mp ⟨C, hrest, hxC⟩ with rfl | ⟨D, hD, hxD⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
      · rintro (rfl | ⟨C, hC, hxC⟩)
        · obtain ⟨D, hD, hxD⟩ := ih.mpr (Or.inl rfl)
          exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
        · simp only [List.mem_cons] at hC
          rcases hC with rfl | hrest
          · exact ⟨C, List.mem_cons_self, hxC⟩
          · obtain ⟨D, hD, hxD⟩ := ih.mpr (Or.inr ⟨C, hrest, hxC⟩)
            exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩

private lemma greedyInsert_disjoint_of_fresh {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (blocks : List (Finset L)) (t : L)
    (hfresh : ∀ C ∈ blocks, t ∉ C)
    (hdisj : blocks.Pairwise Disjoint) :
    (greedyInsert adj blocks t).Pairwise Disjoint := by
  induction blocks with
  | nil => simp [greedyInsert]
  | cons B rest ih =>
    simp only [greedyInsert]
    rw [List.pairwise_cons] at hdisj
    split_ifs with hadj
    · rw [List.pairwise_cons]
      refine ⟨fun D hD => ?_, hdisj.2⟩
      rw [Finset.disjoint_insert_left]
      exact ⟨hfresh D (List.mem_cons_of_mem _ hD), hdisj.1 D hD⟩
    · rw [List.pairwise_cons]
      refine ⟨fun D hD => ?_, ih (fun C hC => hfresh C (List.mem_cons_of_mem _ hC)) hdisj.2⟩
      rw [Finset.disjoint_left]
      intro x hxB hxD
      rcases (greedyInsert_mem_union adj rest t x).mp ⟨D, hD, hxD⟩ with rfl | ⟨E, hE, hxE⟩
      · exact hfresh B List.mem_cons_self hxB
      · exact Finset.disjoint_left.mp (hdisj.1 E hE) hxB hxE

private lemma foldl_greedyInsert_disjoint {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (τ : List L) (blocks : List (Finset L))
    (hnd : τ.Nodup)
    (hfresh : ∀ x ∈ τ, ∀ C ∈ blocks, x ∉ C)
    (hdisj : blocks.Pairwise Disjoint) :
    (τ.foldl (greedyInsert adj) blocks).Pairwise Disjoint := by
  induction τ generalizing blocks with
  | nil => exact hdisj
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    have hfresh_x : ∀ C ∈ blocks, x ∉ C := hfresh x List.mem_cons_self
    have hdisj' := greedyInsert_disjoint_of_fresh adj blocks x hfresh_x hdisj
    refine ih _ hnd.2 (fun y hy C hC hyC => ?_) hdisj'
    rcases (greedyInsert_mem_union adj blocks x y).mp ⟨C, hC, hyC⟩ with rfl | ⟨D, hD, hyD⟩
    · exact hnd.1 hy
    · exact hfresh y (List.mem_cons_of_mem _ hy) D hD hyD

private lemma foldl_greedyInsert_mem_iff {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (τ : List L) (blocks : List (Finset L)) (x : L) :
    (∃ C ∈ τ.foldl (greedyInsert adj) blocks, x ∈ C) ↔
      x ∈ τ ∨ ∃ C ∈ blocks, x ∈ C := by
  induction τ generalizing blocks with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, greedyInsert_mem_union]
    tauto

private lemma greedyInsert_nonempty {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (blocks : List (Finset L)) (t : L)
    (hne : ∀ C ∈ blocks, C.Nonempty) :
    ∀ C ∈ greedyInsert adj blocks t, C.Nonempty := by
  induction blocks with
  | nil =>
    intro C hC; simp only [greedyInsert, List.mem_singleton] at hC; subst hC; exact ⟨t, by simp⟩
  | cons B rest ih =>
    intro C hC; simp only [greedyInsert] at hC
    split_ifs at hC with hadj
    · simp only [List.mem_cons] at hC
      rcases hC with rfl | hrest
      · exact ⟨t, Finset.mem_insert_self _ _⟩
      · exact hne C (List.mem_cons_of_mem _ hrest)
    · simp only [List.mem_cons] at hC
      rcases hC with rfl | hrest
      · exact hne C List.mem_cons_self
      · exact ih (fun D hD => hne D (List.mem_cons_of_mem _ hD)) C hrest

private lemma foldl_greedyInsert_nonempty {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj] (τ : List L) (blocks : List (Finset L))
    (hne : ∀ C ∈ blocks, C.Nonempty) :
    ∀ C ∈ τ.foldl (greedyInsert adj) blocks, C.Nonempty := by
  induction τ generalizing blocks with
  | nil => exact hne
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (greedyInsert_nonempty adj blocks x hne)

private lemma greedyInsert_cluster_pairwise {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hclust : IsClusterGraph adj)
    (blocks : List (Finset L)) (t : L)
    (hfresh : ∀ C ∈ blocks, t ∉ C)
    (hcliq : ∀ C ∈ blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y)
    (hdisj : blocks.Pairwise Disjoint)
    (hsep : blocks.Pairwise (fun C D => ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y))
    (hne : ∀ C ∈ blocks, C.Nonempty) :
    (greedyInsert adj blocks t).Pairwise (fun C D => ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y) := by
  induction blocks with
  | nil => simp [greedyInsert]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hsep hdisj
    simp only [greedyInsert]
    split_ifs with hadj
    · rw [List.pairwise_cons]
      refine ⟨fun D hD x hx y hy hxy => ?_, hsep.2⟩
      simp only [Finset.mem_insert] at hx
      rcases hx with hxt | hxB
      · subst hxt
        obtain ⟨b0, hb0⟩ := hne B List.mem_cons_self
        have htb0 : adj x b0 := hadj b0 hb0
        have hb0y : b0 ≠ y := by
          rintro rfl
          exact Finset.disjoint_left.mp (hdisj.1 D hD) hb0 hy
        exact hsep.1 D hD b0 hb0 y hy (hclust b0 x y (hsym _ _ htb0) hxy hb0y)
      · exact hsep.1 D hD x hxB y hy hxy
    · rw [List.pairwise_cons]
      refine ⟨fun D hD x hxB y hyD hxy => ?_, ?_⟩
      · rcases (greedyInsert_mem_union adj rest t y).mp ⟨D, hD, hyD⟩ with hyt | ⟨E, hE, hyE⟩
        · subst hyt
          apply hadj
          intro v hvB
          by_cases hxv : v = x
          · subst hxv; exact hsym _ _ hxy
          · exact hclust y x v (hsym _ _ hxy) (hcliq B List.mem_cons_self x hxB v hvB (Ne.symm hxv))
              (fun hyv => hfresh B List.mem_cons_self (hyv ▸ hvB))
        · exact hsep.1 E hE x hxB y hyE hxy
      · exact ih (fun C hC => hfresh C (List.mem_cons_of_mem _ hC))
          (fun C hC => hcliq C (List.mem_cons_of_mem _ hC))
          hdisj.2 hsep.2
          (fun C hC => hne C (List.mem_cons_of_mem _ hC))

private lemma foldl_greedyInsert_cluster_pairwise {L : Type} [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hclust : IsClusterGraph adj)
    (τ : List L) (blocks : List (Finset L))
    (hnd : τ.Nodup)
    (hfresh : ∀ x ∈ τ, ∀ C ∈ blocks, x ∉ C)
    (hcliq : ∀ C ∈ blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y)
    (hdisj : blocks.Pairwise Disjoint)
    (hsep : blocks.Pairwise (fun C D => ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y))
    (hne : ∀ C ∈ blocks, C.Nonempty) :
    (τ.foldl (greedyInsert adj) blocks).Pairwise (fun C D => ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y) := by
  induction τ generalizing blocks with
  | nil => exact hsep
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    have hfresh_x : ∀ C ∈ blocks, x ∉ C := hfresh x List.mem_cons_self
    have hcliq' := greedyInsert_isClique adj hsym blocks x hcliq
    have hdisj' := greedyInsert_disjoint_of_fresh adj blocks x hfresh_x hdisj
    have hsep' := greedyInsert_cluster_pairwise adj hsym hclust blocks x hfresh_x hcliq hdisj hsep hne
    have hne' := greedyInsert_nonempty adj blocks x hne
    refine ih _ hnd.2 (fun y hy C hC hyC => ?_) hcliq' hdisj' hsep' hne'
    rcases (greedyInsert_mem_union adj blocks x y).mp ⟨C, hC, hyC⟩ with rfl | ⟨D, hD, hyD⟩
    · exact hnd.1 hy
    · exact hfresh y (List.mem_cons_of_mem _ hy) D hD hyD

private lemma pairwise_symm_forall {α : Type} {R : α → α → Prop}
    (hR : ∀ x y, R x y → R y x)
    {l : List α} (hp : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hab
    · exact hp.1 b hb'
    · exact hR _ _ (hp.1 a ha')
    · exact ih hp.2 a ha' b hb' hab

private lemma greedyCliquePartition_eq_components_of_cluster {L : Type} [Fintype L] [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hclust : IsClusterGraph adj)
    (σ : List L) (hnd : σ.Nodup) (hcov : ∀ x : L, x ∈ σ) :
    greedyCliquePartition adj σ =
      Finset.univ.image (fun x : L => Finset.univ.filter (fun y : L => x = y ∨ adj x y)) := by
  unfold greedyCliquePartition
  set blocks := σ.foldl (greedyInsert adj) []
  have hcliq : ∀ C ∈ blocks, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y :=
    foldl_greedyInsert_isClique adj hsym σ [] (by simp)
  have hdisj : blocks.Pairwise Disjoint :=
    foldl_greedyInsert_disjoint adj σ [] hnd (by simp) List.Pairwise.nil
  have hsep : blocks.Pairwise (fun C D => ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y) :=
    foldl_greedyInsert_cluster_pairwise adj hsym hclust σ [] hnd (by simp) (by simp)
      List.Pairwise.nil List.Pairwise.nil (by simp)
  have hne : ∀ C ∈ blocks, C.Nonempty := foldl_greedyInsert_nonempty adj σ [] (by simp)
  have hsep_all : ∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → ∀ x ∈ C, ∀ y ∈ D, ¬ adj x y :=
    pairwise_symm_forall (fun C D h x hx y hy hadj => h y hy x hx (hsym _ _ hadj)) hsep
  have hmem_all : ∀ x : L, ∃ C ∈ blocks, x ∈ C := by
    intro x
    exact (foldl_greedyInsert_mem_iff adj σ [] x).mpr (Or.inl (hcov x))
  have hblock_eq : ∀ C ∈ blocks, ∀ x ∈ C,
      C = Finset.univ.filter (fun y : L => x = y ∨ adj x y) := by
    intro C hC x hxC
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hyC
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (hcliq C hC x hxC y hyC hxy)
    · rintro (rfl | hxy)
      · exact hxC
      · obtain ⟨D, hD, hyD⟩ := hmem_all y
        by_cases hCD : C = D
        · rwa [hCD]
        · exact absurd hxy (hsep_all C hC D hD hCD x hxC y hyD)
  ext C
  simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hC
    obtain ⟨x, hxC⟩ := hne C hC
    exact ⟨x, (hblock_eq C hC x hxC).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨D, hD, hxD⟩ := hmem_all x
    rwa [← hblock_eq D hD x hxD]

private lemma greedyCliquePartition_fin3_p3 (H : Fin 3 → Fin 3 → Prop) [DecidableRel H]
    (_h00 : ¬ H 0 0) (_h11 : ¬ H 1 1) (_h22 : ¬ H 2 2)
    (_h01 : H 0 1) (h10 : H 1 0) (h12 : H 1 2) (_h21 : H 2 1)
    (h02 : ¬ H 0 2) (h20 : ¬ H 2 0) :
    greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∧
    greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) ∧
    greedyCliquePartition H [0, 1, 2] ≠ greedyCliquePartition H [2, 1, 0] := by
  have h1 : greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := by
    have hstep1 : (∀ v ∈ ({0} : Finset (Fin 3)), H 1 v) := by
      intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; exact h10
    have hstep2 : ¬ (∀ v ∈ insert (1 : Fin 3) ({0} : Finset (Fin 3)), H 2 v) := by
      intro hall; exact h20 (hall 0 (by simp))
    have hpair : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = ({0, 1} : Finset (Fin 3)) := by
      ext x; fin_cases x <;> decide
    have hfold : ([0, 1, 2] : List (Fin 3)).foldl (greedyInsert H) [] = [{0, 1}, {2}] := by
      change greedyInsert H (greedyInsert H (greedyInsert H [] 0) 1) 2 = [{0, 1}, {2}]
      dsimp only [greedyInsert]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hstep1)]
      dsimp only [greedyInsert]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hstep2)]
      rw [hpair]
    unfold greedyCliquePartition
    rw [hfold]
    simp
  have h2 : greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) := by
    have hstep1 : (∀ v ∈ ({2} : Finset (Fin 3)), H 1 v) := by
      intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; exact h12
    have hstep2 : ¬ (∀ v ∈ insert (1 : Fin 3) ({2} : Finset (Fin 3)), H 0 v) := by
      intro hall; exact h02 (hall 2 (by simp))
    have hpair : insert (1 : Fin 3) ({2} : Finset (Fin 3)) = ({2, 1} : Finset (Fin 3)) := by
      ext x; fin_cases x <;> decide
    have hfold : ([2, 1, 0] : List (Fin 3)).foldl (greedyInsert H) [] = [{2, 1}, {0}] := by
      change greedyInsert H (greedyInsert H (greedyInsert H [] 2) 1) 0 = [{2, 1}, {0}]
      dsimp only [greedyInsert]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hstep1)]
      dsimp only [greedyInsert]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hstep2)]
      rw [hpair]
    unfold greedyCliquePartition
    rw [hfold]
    simp
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hmem : ({0, 1} : Finset (Fin 3)) ∈ ({{2, 1}, {0}} : Finset (Finset (Fin 3))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hA | hB
  · have : (0 : Fin 3) ∈ ({2, 1} : Finset (Fin 3)) := by rw [← hA]; simp
    revert this; decide
  · have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by rw [← hB]; simp
    revert this; decide

/-- Theorem 12 (Order-Dependence Characterization of Greedy Clique Tag Partitioning). -/
theorem greedy_clique_partition_cluster_characterization
    (L : Type) [Fintype L] [DecidableEq L]
    (adj : L → L → Prop) [DecidableRel adj]
    (hirr : ∀ x : L, ¬ adj x x) (hsym : ∀ x y : L, adj x y → adj y x)
    (B K s : ℕ) (hB : 2 ≤ B) (hBeven : Even B) (hK : 1 ≤ K) (hs : 1 ≤ s) :
    ((∀ σ₁ σ₂ : List L, (σ₁.Nodup ∧ ∀ x : L, x ∈ σ₁) → (σ₂.Nodup ∧ ∀ x : L, x ∈ σ₂) →
        greedyCliquePartition adj σ₁ = greedyCliquePartition adj σ₂) ↔
      IsClusterGraph adj) ∧
    (4 ≤ B →
      let U := B ^ K
      let vals : Fin 3 → Fin s → ℤ := fun t _ =>
        if t = 0 then ((U / 2 : ℕ) : ℤ)
        else if t = 1 then (U : ℤ)
        else ((3 * U / 2 - 1 : ℕ) : ℤ)
      let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
      H 0 1 ∧ H 1 2 ∧ ¬ H 0 2 ∧
      (∀ [DecidableRel H],
        greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [0, 1, 2] ≠ greedyCliquePartition H [2, 1, 0]) ∧
      (((3 * U / 2 - 1 : ℕ) : ℝ) / ((U / 2 : ℕ) : ℝ) = 3 - 2 / (U : ℝ))) ∧
    (6 ≤ B ^ K →
      let U := B ^ K
      let vals : Fin 3 → Fin s → ℤ := fun t _ =>
        if t = 0 then 1
        else if t = 1 then 0
        else (((U / 2 : ℕ) : ℤ) - 1)
      let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
      H 0 1 ∧ H 1 2 ∧ ¬ H 0 2 ∧
      (∀ [DecidableRel H],
        greedyCliquePartition H [0, 1, 2] = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [2, 1, 0] = ({{2, 1}, {0}} : Finset (Finset (Fin 3))) ∧
        greedyCliquePartition H [0, 1, 2] ≠ greedyCliquePartition H [2, 1, 0]) ∧
      (((((U / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ) = ((U : ℕ) : ℝ) / 2 - 1)) := by
  have hiff : (∀ σ₁ σ₂ : List L, (σ₁.Nodup ∧ ∀ x : L, x ∈ σ₁) →
      (σ₂.Nodup ∧ ∀ x : L, x ∈ σ₂) →
      greedyCliquePartition adj σ₁ = greedyCliquePartition adj σ₂) ↔ IsClusterGraph adj := by
    constructor
    · intro hindep a b c hab hbc hac
      by_contra hnac
      have hab_ne : a ≠ b := fun h => hirr a (h ▸ hab)
      have hbc_ne : b ≠ c := fun h => hirr b (h ▸ hbc)
      set restFin : Finset L := ((Finset.univ.erase a).erase b).erase c
      set rest : List L := restFin.toList
      have hrest_nd : rest.Nodup := Finset.nodup_toList restFin
      have ha_nr : a ∉ rest := by simp [rest, restFin]
      have hb_nr : b ∉ rest := by simp [rest, restFin]
      have hc_nr : c ∉ rest := by simp [rest, restFin]
      let σ₁ : List L := a :: b :: c :: rest
      let σ₂ : List L := c :: b :: a :: rest
      have hσ₁ : σ₁.Nodup ∧ ∀ x : L, x ∈ σ₁ := by
        refine ⟨?_, ?_⟩
        · simp [σ₁, hab_ne, hac, hbc_ne, ha_nr, hb_nr, hc_nr, hrest_nd]
        · intro x
          by_cases hxa : x = a
          · subst hxa; simp [σ₁]
          · by_cases hxb : x = b
            · subst hxb; simp [σ₁]
            · by_cases hxc : x = c
              · subst hxc; simp [σ₁]
              · simp [σ₁, rest, restFin, hxa, hxb, hxc]
      have hσ₂ : σ₂.Nodup ∧ ∀ x : L, x ∈ σ₂ := by
        refine ⟨?_, ?_⟩
        · simp [σ₂, hab_ne.symm, hac.symm, hbc_ne.symm, ha_nr, hb_nr, hc_nr, hrest_nd]
        · intro x
          by_cases hxa : x = a
          · subst hxa; simp [σ₂]
          · by_cases hxb : x = b
            · subst hxb; simp [σ₂]
            · by_cases hxc : x = c
              · subst hxc; simp [σ₂]
              · simp [σ₂, rest, restFin, hxa, hxb, hxc]
      have heq := hindep σ₁ σ₂ hσ₁ hσ₂
      -- In σ₁, first two steps put {b, a} into one block, so some block D ∈ Π(σ₁) contains a and b
      have hfold1 : σ₁.foldl (greedyInsert adj) [] =
          (c :: rest).foldl (greedyInsert adj) [insert b {a}] := by
        have hba : ∀ v ∈ ({a} : Finset L), adj b v := by
          intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; exact hsym _ _ hab
        change (c :: rest).foldl (greedyInsert adj) (greedyInsert adj (greedyInsert adj [] a) b) = _
        dsimp only [greedyInsert]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hba)]
      obtain ⟨D₁, hD₁mem, hD₁sub⟩ := foldl_greedyInsert_exists_superset adj (c :: rest)
        [insert b {a}] (insert b {a}) List.mem_cons_self
      rw [← hfold1] at hD₁mem
      have hD₁in2 : D₁ ∈ σ₂.foldl (greedyInsert adj) [] := by
        have : D₁ ∈ greedyCliquePartition adj σ₁ := List.mem_toFinset.mpr hD₁mem
        rw [heq] at this
        exact List.mem_toFinset.mp this
      -- In σ₂, first two steps put {b, c} into one block, so some block D₂ ∈ Π(σ₂) contains b and c
      have hfold2 : σ₂.foldl (greedyInsert adj) [] =
          (a :: rest).foldl (greedyInsert adj) [insert b {c}] := by
        have hbc' : ∀ v ∈ ({c} : Finset L), adj b v := by
          intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; exact hbc
        change (a :: rest).foldl (greedyInsert adj) (greedyInsert adj (greedyInsert adj [] c) b) = _
        dsimp only [greedyInsert]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbc')]
      obtain ⟨D₂, hD₂mem, hD₂sub⟩ := foldl_greedyInsert_exists_superset adj (a :: rest)
        [insert b {c}] (insert b {c}) List.mem_cons_self
      rw [← hfold2] at hD₂mem
      -- Both D₁ and D₂ belong to σ₂'s pairwise-disjoint clique list and both contain b, so D₁ = D₂
      have hdisj2 := foldl_greedyInsert_disjoint adj σ₂ [] hσ₂.1 (by simp) List.Pairwise.nil
      have hdisj2_all := pairwise_symm_forall (fun _ _ h => h.symm) hdisj2
      have hcliq2 := foldl_greedyInsert_isClique adj hsym σ₂ [] (by simp)
      have hbD₁ : b ∈ D₁ := hD₁sub (Finset.mem_insert_self b {a})
      have haD₁ : a ∈ D₁ := hD₁sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
      have hbD₂ : b ∈ D₂ := hD₂sub (Finset.mem_insert_self b {c})
      have hcD₂ : c ∈ D₂ := hD₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      have hD12 : D₁ = D₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj2_all D₁ hD₁in2 D₂ hD₂mem hne) hbD₁ hbD₂
      subst hD12
      exact hnac (hcliq2 D₁ hD₁in2 a haD₁ c hcD₂ hac)
    · intro hclust σ₁ σ₂ hσ₁ hσ₂
      rw [greedyCliquePartition_eq_components_of_cluster adj hsym hclust σ₁ hσ₁.1 hσ₁.2,
          greedyCliquePartition_eq_components_of_cluster adj hsym hclust σ₂ hσ₂.1 hσ₂.2]
  have hthm11 := multiscale_tolerance_transitivity_and_drift B K hB hBeven hK
  refine ⟨hiff, ?_, ?_⟩
  · intro hB4
    dsimp only
    set U := B ^ K
    let vals : Fin 3 → Fin s → ℤ := fun t _ =>
      if t = 0 then ((U / 2 : ℕ) : ℤ)
      else if t = 1 then (U : ℤ)
      else ((3 * U / 2 - 1 : ℕ) : ℤ)
    let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
    obtain ⟨_, _, _, hab, hbc, hnac, hrat⟩ := hthm11.2.2.2.2.1 hB4
    have hcard : s ≤ (Finset.univ ∩ (Finset.univ : Finset (Fin s))).card := by
      simp [Fintype.card_fin]
    have h01 : H 0 1 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using hab⟩
    have h10 : H 1 0 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using simBK_symm B K hab⟩
    have h12 : H 1 2 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using hbc⟩
    have h21 : H 2 1 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using simBK_symm B K hbc⟩
    have h02 : ¬ H 0 2 := fun h => hnac (by simpa [vals] using h.2.2 ⟨0, by omega⟩ (by simp))
    have h20 : ¬ H 2 0 := fun h => hnac (simBK_symm B K (by simpa [vals] using h.2.2 ⟨0, by omega⟩ (by simp)))
    have hirrH : ∀ x : Fin 3, ¬ H x x := fun x h => h.1 rfl
    refine ⟨h01, h12, h02, ?_, hrat⟩
    intro inst
    exact greedyCliquePartition_fin3_p3 H (hirrH 0) (hirrH 1) (hirrH 2)
      h01 h10 h12 h21 h02 h20
  · intro hU6
    dsimp only
    set U := B ^ K
    let vals : Fin 3 → Fin s → ℤ := fun t _ =>
      if t = 0 then 1
      else if t = 1 then 0
      else (((U / 2 : ℕ) : ℤ) - 1)
    let H := tagCompatAdj B K s (fun _ : Fin 3 => (Finset.univ : Finset (Fin s))) vals
    obtain ⟨h10_s, h0c_s, hn1c_s, _⟩ := hthm11.2.1.2 hU6
    have hcard : s ≤ (Finset.univ ∩ (Finset.univ : Finset (Fin s))).card := by
      simp [Fintype.card_fin]
    have h01 : H 0 1 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using h10_s⟩
    have h10 : H 1 0 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using simBK_symm B K h10_s⟩
    have h12 : H 1 2 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using h0c_s⟩
    have h21 : H 2 1 := ⟨by decide, hcard, fun _ _ => by simpa [vals] using simBK_symm B K h0c_s⟩
    have h02 : ¬ H 0 2 := fun h => hn1c_s (by simpa [vals] using h.2.2 ⟨0, by omega⟩ (by simp))
    have h20 : ¬ H 2 0 := fun h => hn1c_s (simBK_symm B K (by simpa [vals] using h.2.2 ⟨0, by omega⟩ (by simp)))
    have hirrH : ∀ x : Fin 3, ¬ H x x := fun x h => h.1 rfl
    have hUeven : Even U := by
      cases K with
      | zero => omega
      | succ m => change Even (B ^ (m + 1)); rw [pow_succ]; exact hBeven.mul_left _
    obtain ⟨t, ht⟩ := hUeven
    have hrat : (((((U / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / (1 : ℝ)) = ((U : ℕ) : ℝ) / 2 - 1 := by
      rw [div_one]
      have hdiv : U / 2 = t := by omega
      have hUt : (U : ℝ) = 2 * (t : ℝ) := by
        have : U = 2 * t := by omega
        exact_mod_cast this
      rw [hdiv, hUt]
      push_cast
      ring
    refine ⟨h01, h12, h02, ?_, hrat⟩
    intro inst
    exact greedyCliquePartition_fin3_p3 H (hirrH 0) (hirrH 1) (hirrH 2)
      h01 h10 h12 h21 h02 h20

end IntervalFlowRoundingGap
