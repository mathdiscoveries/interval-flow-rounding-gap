/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.Paths
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Half-Open Round-Half-Up Cycle Consistency, Non-Negative Consistency, Total Unimodularity,
and Sign-Gate Failure Modes (`IntervalFlowRoundingGap.IntegerConsistency`)

Proves Compared Theorems 9 and 10, for connected `G` with `n ≥ 2`, integer units `u_e ≥ 1` and
integer reports with `u_e ∣ y_e`:
- `half_open_round_half_up_cycle_consistency` (Theorem 9): exact rational-floor identity,
  bidirected cycle-consistency iff, exact odd/even tightening `Δ_box(C)`, exact-unit residual
  tightening, and the asymmetric quarterly mixed-scale witness `[-1000, +998]`.
- `nonneg_integer_consistency_and_sign_gate_failures` (Theorem 10): Poincaré total unimodularity
  of `nonnegConstraintMatrix G`, exact non-negative integer consistency iff via `D_{≥0}(y, u)`,
  necessary negative-difference bound, and connected false-refusal / false-acceptance witnesses.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Integer Round-Half-Up Preimage & Exact Floor Identity -/

lemma intCumPotential_zero {n : ℕ} (q : Fin n → ℤ) : intCumPotential q 0 = 0 := by
  simp [intCumPotential]

lemma intCumPotential_succ {n : ℕ} (q : Fin n → ℤ) (r : Fin n) :
    intCumPotential q r.succ - intCumPotential q r.castSucc = q r := by
  unfold intCumPotential
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n,
      (if k.val < r.succ.val then q k else 0) - (if k.val < r.castSucc.val then q k else 0) =
      if k = r then q r else 0 := by
    intro k
    by_cases hkr : k = r
    · subst hkr
      simp only [Fin.val_succ, Fin.val_castSucc, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
        lt_self_iff_false, sub_zero]
    · have hne : k.val ≠ r.val := fun h => hkr (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc, hkr, ↓reduceIte]
      by_cases hlt : k.val < r.val
      · have hlt2 : k.val < r.val + 1 := by omega
        simp [hlt, hlt2]
      · have hge2 : ¬ k.val < r.val + 1 := by omega
        simp [hlt, hge2]
  simp_rw [hterm]
  simp

lemma intCumPotential_of_diffs {n : ℕ} (P : Fin (n + 1) → ℤ) (hP0 : P 0 = 0) :
    ∀ v : Fin (n + 1), intCumPotential (fun r : Fin n => P r.succ - P r.castSucc) v = P v := by
  intro v
  rcases v with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, intCumPotential_zero, hP0]
  | succ k ih =>
    have hk : k < n := by omega
    let r : Fin n := ⟨k, hk⟩
    have hstep := intCumPotential_succ (fun r : Fin n => P r.succ - P r.castSucc) r
    have hcast : r.castSucc = ⟨k, by omega⟩ := rfl
    have hsucc : r.succ = ⟨k + 1, hm⟩ := rfl
    rw [hcast, hsucc] at hstep
    have hprev := ih (by omega)
    omega

lemma roundHalfUp_ediv_eq_rat_floor (m : ℕ) (hm : 1 ≤ m) (x : ℤ) :
    Int.ediv (x + ((m / 2 : ℕ) : ℤ)) (m : ℤ) = Int.floor ((x : ℚ) / (m : ℚ) + 1 / 2) := by
  symm
  rw [Int.floor_eq_iff]
  set q : ℤ := Int.ediv (x + ((m / 2 : ℕ) : ℤ)) (m : ℤ)
  set r : ℤ := Int.emod (x + ((m / 2 : ℕ) : ℤ)) (m : ℤ)
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hm_qpos : (0 : ℚ) < (m : ℚ) := by positivity
  have hdiv : (m : ℤ) * q + r = x + ((m / 2 : ℕ) : ℤ) := Int.mul_ediv_add_emod _ _
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < (m : ℤ) := Int.emod_lt_of_pos _ hm_pos
  have h2m : 0 ≤ (m : ℤ) - 2 * ((m / 2 : ℕ) : ℤ) ∧ (m : ℤ) - 2 * ((m / 2 : ℕ) : ℤ) ≤ 1 := by
    omega
  have hint_lo : 2 * (m : ℤ) * q ≤ 2 * x + (m : ℤ) := by nlinarith
  have hint_hi : 2 * x + (m : ℤ) < 2 * (m : ℤ) * (q + 1) := by nlinarith
  have hq_lo : (2 : ℚ) * (m : ℚ) * (q : ℚ) ≤ 2 * (x : ℚ) + (m : ℚ) := by exact_mod_cast hint_lo
  have hq_hi : 2 * (x : ℚ) + (m : ℚ) < (2 : ℚ) * (m : ℚ) * ((q : ℚ) + 1) := by
    exact_mod_cast hint_hi
  have h2m_pos : (0 : ℚ) < 2 * (m : ℚ) := by positivity
  constructor
  · have hrew : (x : ℚ) / (m : ℚ) + 1 / 2 = (2 * (x : ℚ) + (m : ℚ)) / (2 * (m : ℚ)) := by
      field_simp
    rw [hrew, le_div_iff₀ h2m_pos]
    linarith
  · have hrew : (x : ℚ) / (m : ℚ) + 1 / 2 = (2 * (x : ℚ) + (m : ℚ)) / (2 * (m : ℚ)) := by
      field_simp
    rw [hrew, div_lt_iff₀ h2m_pos]
    linarith

lemma roundHalfUp_eq_iff (u : ℕ) (hu : 1 ≤ u) (y : ℤ) (hy : (u : ℤ) ∣ y) (x : ℤ) :
    roundHalfUp u x = y ↔ y - ((u / 2 : ℕ) : ℤ) ≤ x ∧ x ≤ y + (((u - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hy
  unfold roundHalfUp
  have hu_ne : (u : ℤ) ≠ 0 := by omega
  have hu_pos : (0 : ℤ) < (u : ℤ) := by omega
  rw [mul_right_inj' hu_ne]
  constructor
  · intro heq
    have hrem := Int.mul_ediv_add_emod (x + ((u / 2 : ℕ) : ℤ)) (u : ℤ)
    have hr0 : 0 ≤ (x + ((u / 2 : ℕ) : ℤ)) % (u : ℤ) := Int.emod_nonneg _ hu_ne
    have hr1 : (x + ((u / 2 : ℕ) : ℤ)) % (u : ℤ) < (u : ℤ) := Int.emod_lt_of_pos _ hu_pos
    change (x + ((u / 2 : ℕ) : ℤ)) / (u : ℤ) = m at heq
    rw [heq] at hrem
    omega
  · rintro ⟨hlo, hhi⟩
    have hdecomp : x + ((u / 2 : ℕ) : ℤ) = (u : ℤ) * m + (x + ((u / 2 : ℕ) : ℤ) - (u : ℤ) * m) := by
      ring
    have hr0 : 0 ≤ x + ((u / 2 : ℕ) : ℤ) - (u : ℤ) * m := by omega
    have hr1 : x + ((u / 2 : ℕ) : ℤ) - (u : ℤ) * m < (u : ℤ) := by omega
    change (x + ((u / 2 : ℕ) : ℤ)) / (u : ℤ) = m
    rw [hdecomp, Int.mul_add_ediv_left _ _ hu_ne, Int.ediv_eq_zero_of_lt hr0 hr1, add_zero]

/-! ### 2. Bidirected Cycle Consistency and Exact Odd/Even Tightening (Theorem 9) -/

private lemma rhu_walk_intWeight_eq {n : ℕ} {G : SpanGraph n}
    (u : G.Edge → ℕ) (y : G.Edge → ℤ) {a b : Fin (n + 1)}
    (c : DirWalk (bidirSrc G) (bidirDst G) a b) :
    c.intWeight (rhuArcWeight u y) =
      fwdYSum y c.arcs - bwdYSum y c.arcs + fwdBSum u c.arcs + bwdASum u c.arcs := by
  induction c with
  | nil _ => simp [DirWalk.intWeight, DirWalk.arcs, fwdYSum, bwdYSum, fwdBSum, bwdASum]
  | cons arc hs hd rest ih =>
    cases arc with
    | inl e =>
      simp only [DirWalk.intWeight, DirWalk.arcs, rhuArcWeight, fwdYSum, bwdYSum, fwdBSum, bwdASum,
        List.map_cons, List.sum_cons] at ih ⊢
      omega
    | inr e =>
      simp only [DirWalk.intWeight, DirWalk.arcs, rhuArcWeight, fwdYSum, bwdYSum, fwdBSum, bwdASum,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

private lemma potential_le_intWeight {V A : Type} {src dst : A → V} (w : A → ℤ)
    (P : V → ℤ) (hP : ∀ a : A, P (dst a) - P (src a) ≤ w a) {u v : V}
    (p : DirWalk src dst u v) : P v - P u ≤ p.intWeight w := by
  induction p with
  | nil _ => simp [DirWalk.intWeight]
  | cons a hs hd rest ih =>
    have ha := hP a
    rw [hs, hd] at ha
    simp only [DirWalk.intWeight]
    omega

private lemma bidir_reachable_of_connected {n : ℕ} (G : SpanGraph n) (hconn : G.IsConnected)
    (u v : Fin (n + 1)) : Nonempty (DirWalk (bidirSrc G) (bidirDst G) u v) := by
  obtain ⟨p⟩ := hconn u v
  refine ⟨p.mapArcs (fun a => if a.2 then Sum.inl a.1.1 else Sum.inr a.1.1) ?_ ?_⟩
  · intro a; rcases a with ⟨x, b⟩; cases b <;> rfl
  · intro a; rcases a with ⟨x, b⟩; cases b <;> rfl

private lemma delta_box_list {n : ℕ} {G : SpanGraph n} (u : G.Edge → ℕ) (hu : ∀ e, 1 ≤ u e)
    (L : List (G.Edge ⊕ G.Edge)) :
    ((L.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum -
        ((fwdBSum u L + bwdASum u L : ℤ) : ℝ) =
      ((L.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
          (fun _ => false)) : ℕ) : ℝ) +
        (1 / 2 : ℝ) *
          ((L.countP fun a => decide (u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) ∧
    ((L.map fun a =>
        if u (Sum.elim id id a) = 1 then (0 : ℝ) else ((u (Sum.elim id id a) : ℝ) / 2)).sum -
        ((fwdBSum u L + bwdASum u L : ℤ) : ℝ) =
      ((L.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
          (fun _ => false)) : ℕ) : ℝ) +
        (1 / 2 : ℝ) *
          ((L.countP fun a =>
            decide (3 ≤ u (Sum.elim id id a) ∧ u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) := by
  induction L with
  | nil => simp [fwdBSum, bwdASum]
  | cons a rest ih =>
    have h1 := ih.1
    have h2 := ih.2
    cases a with
    | inl e =>
      have hue : 1 ≤ u e := hu e
      have hfb : ((fwdBSum u (Sum.inl e :: rest) + bwdASum u (Sum.inl e :: rest) : ℤ) : ℝ) =
          (((u e - 1) / 2 : ℕ) : ℝ) + ((fwdBSum u rest + bwdASum u rest : ℤ) : ℝ) := by
        have hZ : fwdBSum u (Sum.inl e :: rest) + bwdASum u (Sum.inl e :: rest) =
            (((u e - 1) / 2 : ℕ) : ℤ) + (fwdBSum u rest + bwdASum u rest) := by
          simp [fwdBSum, bwdASum]; ring
        rw [hZ, Int.cast_add, Int.cast_natCast]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Sum.elim_inl, id_eq, hfb]
      by_cases hmod : u e % 2 = 0
      · have hge2 : 2 ≤ u e := by omega
        have hne1 : u e ≠ 1 := by omega
        have hdiv : ((u e - 1) / 2 : ℕ) * 2 + 2 = u e := by omega
        have hdivR : (((u e - 1) / 2 : ℕ) : ℝ) * 2 + 2 = (u e : ℝ) := by exact_mod_cast hdiv
        simp only [hmod, hge2, hne1, and_self, decide_true, ↓reduceIte, Nat.zero_ne_one,
          decide_false, Bool.false_eq_true, and_false, Nat.cast_add, Nat.cast_one]
        constructor <;> linarith
      · have hodd : u e % 2 = 1 := by omega
        have hdiv : ((u e - 1) / 2 : ℕ) * 2 + 1 = u e := by omega
        have hdivR : (((u e - 1) / 2 : ℕ) : ℝ) * 2 + 1 = (u e : ℝ) := by exact_mod_cast hdiv
        by_cases hu1 : u e = 1
        · simp only [hu1, Nat.one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, decide_true, Nat.reduceLeDiff, false_and, Nat.cast_add, Nat.cast_one]
          constructor <;> linarith
        · have hge3 : 3 ≤ u e := by omega
          simp only [hu1, hodd, hge3, Nat.one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, decide_true, and_self, Nat.cast_add, Nat.cast_one]
          constructor <;> linarith
    | inr e =>
      have hue : 1 ≤ u e := hu e
      have hfb : ((fwdBSum u (Sum.inr e :: rest) + bwdASum u (Sum.inr e :: rest) : ℤ) : ℝ) =
          ((u e / 2 : ℕ) : ℝ) + ((fwdBSum u rest + bwdASum u rest : ℤ) : ℝ) := by
        have hZ : fwdBSum u (Sum.inr e :: rest) + bwdASum u (Sum.inr e :: rest) =
            ((u e / 2 : ℕ) : ℤ) + (fwdBSum u rest + bwdASum u rest) := by
          simp [fwdBSum, bwdASum]; ring
        rw [hZ, Int.cast_add, Int.cast_natCast]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Sum.elim_inr, id_eq, hfb]
      by_cases hmod : u e % 2 = 0
      · have hne1 : u e ≠ 1 := by omega
        have hdiv : (u e / 2 : ℕ) * 2 = u e := by omega
        have hdivR : ((u e / 2 : ℕ) : ℝ) * 2 = (u e : ℝ) := by exact_mod_cast hdiv
        simp only [hmod, hne1, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, decide_false,
          and_false, add_zero]
        constructor <;> linarith
      · have hodd : u e % 2 = 1 := by omega
        have hdiv : (u e / 2 : ℕ) * 2 + 1 = u e := by omega
        have hdivR : ((u e / 2 : ℕ) : ℝ) * 2 + 1 = (u e : ℝ) := by exact_mod_cast hdiv
        by_cases hu1 : u e = 1
        · simp only [hu1, Bool.false_eq_true, ↓reduceIte, decide_true, Nat.reduceLeDiff,
            false_and, decide_false, Nat.cast_add, Nat.cast_one]
          constructor <;> linarith
        · have hge3 : 3 ≤ u e := by omega
          simp only [hu1, hodd, hge3, Bool.false_eq_true, ↓reduceIte, decide_true, and_self,
            Nat.cast_add, Nat.cast_one]
          constructor <;> linarith

/-- Theorem 9 (Exact Half-Open Round-Half-Up Integer Cycle Consistency). -/
theorem half_open_round_half_up_cycle_consistency
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (u : G.Edge → ℕ) (hu : ∀ e : G.Edge, 1 ≤ u e)
    (y : G.Edge → ℤ) (hy : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)) :
    ((∀ (m : ℕ), 1 ≤ m → ∀ x : ℤ,
        Int.ediv (x + ((m / 2 : ℕ) : ℤ)) (m : ℤ) =
          Int.floor ((x : ℚ) / (m : ℚ) + 1 / 2)) ∧
      ((∃ q : Fin n → ℤ, ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔
        ∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
          bwdYSum y c.arcs - fwdYSum y c.arcs ≤ fwdBSum u c.arcs + bwdASum u c.arcs)) ∧
    (∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
      ((c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum -
          ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) =
        ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _e => false)) : ℕ) : ℝ) +
          (1 / 2 : ℝ) *
            ((c.arcs.countP fun a => decide (u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) ∧
      (0 < (c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum -
            ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) ↔
        (∃ a ∈ c.arcs,
          Sum.elim (fun e => (2 ≤ u e ∧ u e % 2 = 0) ∨ u e % 2 = 1)
            (fun e => u e % 2 = 1) a)) ∧
      ((c.arcs.map fun a =>
          if u (Sum.elim id id a) = 1 then (0 : ℝ) else ((u (Sum.elim id id a) : ℝ) / 2)).sum -
          ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) =
        ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _e => false)) : ℕ) : ℝ) +
          (1 / 2 : ℝ) *
            ((c.arcs.countP fun a =>
              decide (3 ≤ u (Sum.elim id id a) ∧ u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ))) ∧
    (∀ y5 : (cycleSpanGraph 4 (Nat.le_add_left 2 2)).Edge → ℤ,
      (∀ e, ((quarterlyMixedUnits e : ℤ) ∣ y5 e)) →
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
      (∃ q : Fin 4 → ℤ, ∀ e, roundHalfUp (quarterlyMixedUnits e) (intSpanVal q e.1) = y5 e) ↔
        (-1000 : ℤ) ≤ y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ∧
        y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ≤ 998) := by
  -- Part 1: exact cycle consistency iff
  have hiff1 : (∃ q : Fin n → ℤ, ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔
      ∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
        bwdYSum y c.arcs - fwdYSum y c.arcs ≤ fwdBSum u c.arcs + bwdASum u c.arcs := by
    constructor
    · rintro ⟨q, hq⟩ v c
      have hP : ∀ a : G.Edge ⊕ G.Edge,
          intCumPotential q (bidirDst G a) - intCumPotential q (bidirSrc G a) ≤
            rhuArcWeight u y a := by
        intro a
        cases a with
        | inl e =>
          have h := (roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e) (intSpanVal q e.1)).mp (hq e)
          simp only [bidirDst, bidirSrc, rhuArcWeight, intSpanVal] at h ⊢
          omega
        | inr e =>
          have h := (roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e) (intSpanVal q e.1)).mp (hq e)
          simp only [bidirDst, bidirSrc, rhuArcWeight, intSpanVal] at h ⊢
          omega
      have htel := potential_le_intWeight (rhuArcWeight u y) (intCumPotential q) hP c
      rw [rhu_walk_intWeight_eq u y c] at htel
      omega
    · intro hcyc
      have hnoNeg : ¬ HasNegIntDirCycle (bidirSrc G) (bidirDst G) (rhuArcWeight u y) := by
        rintro ⟨v, c, hlt⟩
        rw [rhu_walk_intWeight_eq u y c] at hlt
        have hc := hcyc v c
        omega
      obtain ⟨P, hP0, hP⟩ := exists_int_potential_of_no_neg_cycle (bidirSrc G) (bidirDst G)
        (rhuArcWeight u y) 0 (fun v => bidir_reachable_of_connected G hconn 0 v) hnoNeg
      refine ⟨fun r => P r.succ - P r.castSucc, fun e => ?_⟩
      rw [roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e)]
      have hspan : intSpanVal (fun r => P r.succ - P r.castSucc) e.1 = P e.1.2 - P e.1.1 := by
        unfold intSpanVal
        rw [intCumPotential_of_diffs P hP0 e.1.2, intCumPotential_of_diffs P hP0 e.1.1]
      rw [hspan]
      have hfwd := hP (Sum.inl e)
      have hbwd := hP (Sum.inr e)
      simp only [bidirDst, bidirSrc, rhuArcWeight] at hfwd hbwd
      omega
  -- Part 2: tightening
  have hpart2 : ∀ (v : Fin (n + 1)) (c : DirWalk (bidirSrc G) (bidirDst G) v v),
      ((c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum -
          ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) =
        ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _ => false)) : ℕ) : ℝ) +
          (1 / 2 : ℝ) *
            ((c.arcs.countP fun a => decide (u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) ∧
      (0 < (c.arcs.map fun a => ((u (Sum.elim id id a) : ℝ) / 2)).sum -
            ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) ↔
        (∃ a ∈ c.arcs,
          Sum.elim (fun e => (2 ≤ u e ∧ u e % 2 = 0) ∨ u e % 2 = 1)
            (fun e => u e % 2 = 1) a)) ∧
      ((c.arcs.map fun a =>
          if u (Sum.elim id id a) = 1 then (0 : ℝ) else ((u (Sum.elim id id a) : ℝ) / 2)).sum -
          ((fwdBSum u c.arcs + bwdASum u c.arcs : ℤ) : ℝ) =
        ((c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
            (fun _ => false)) : ℕ) : ℝ) +
          (1 / 2 : ℝ) *
            ((c.arcs.countP fun a =>
              decide (3 ≤ u (Sum.elim id id a) ∧ u (Sum.elim id id a) % 2 = 1) : ℕ) : ℝ)) := by
    intro v c
    obtain ⟨heq1, heq2⟩ := delta_box_list u hu c.arcs
    refine ⟨heq1, ?_, heq2⟩
    rw [heq1]
    set k1 := c.arcs.countP (Sum.elim (fun e => decide (2 ≤ u e ∧ u e % 2 = 0))
      (fun _ => false))
    set k2 := c.arcs.countP fun a => decide (u (Sum.elim id id a) % 2 = 1)
    have hpos_iff : 0 < (k1 : ℝ) + (1 / 2 : ℝ) * (k2 : ℝ) ↔ 0 < k1 ∨ 0 < k2 := by
      constructor
      · intro hlt
        by_contra h0
        push_neg at h0
        have hk1 : k1 = 0 := by omega
        have hk2 : k2 = 0 := by omega
        rw [hk1, hk2] at hlt
        norm_num at hlt
      · rintro (h | h)
        · have : (1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast h
          have : (0 : ℝ) ≤ (k2 : ℝ) := Nat.cast_nonneg k2
          linarith
        · have : (0 : ℝ) ≤ (k1 : ℝ) := Nat.cast_nonneg k1
          have : (1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast h
          linarith
    rw [hpos_iff, List.countP_pos_iff, List.countP_pos_iff]
    constructor
    · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hp⟩)
      · refine ⟨a, ha, ?_⟩
        cases a with
        | inl e => simp only [Sum.elim_inl, decide_eq_true_eq] at hp ⊢; exact Or.inl hp
        | inr e => simp only [Sum.elim_inr] at hp; exact absurd hp (by decide)
      · cases a with
        | inl e =>
          simp only [Sum.elim_inl, id_eq] at hp
          exact ⟨Sum.inl e, ha, Or.inr (of_decide_eq_true hp)⟩
        | inr e =>
          simp only [Sum.elim_inr, id_eq] at hp
          exact ⟨Sum.inr e, ha, show u e % 2 = 1 from of_decide_eq_true hp⟩
    · rintro ⟨a, ha, hp⟩
      cases a with
      | inl e =>
        simp only [Sum.elim_inl] at hp
        rcases hp with h | h
        · exact Or.inl ⟨Sum.inl e, ha, by simp [h]⟩
        · exact Or.inr ⟨Sum.inl e, ha, by simp [h]⟩
      | inr e =>
        simp only [Sum.elim_inr] at hp
        exact Or.inr ⟨Sum.inr e, ha, by simp [hp]⟩
  -- Part 3: quarterly mixed-scale C_5 witness
  have hpart3 : ∀ y5 : (cycleSpanGraph 4 (by omega)).Edge → ℤ,
      (∀ e, ((quarterlyMixedUnits e : ℤ) ∣ y5 e)) →
      let e1 : (cycleSpanGraph 4 (by omega)).Edge := cycleAtomicEdge 4 (by omega) 0
      let e2 : (cycleSpanGraph 4 (by omega)).Edge := cycleAtomicEdge 4 (by omega) 1
      let e3 : (cycleSpanGraph 4 (by omega)).Edge := cycleAtomicEdge 4 (by omega) 2
      let e4 : (cycleSpanGraph 4 (by omega)).Edge := cycleAtomicEdge 4 (by omega) 3
      let eF : (cycleSpanGraph 4 (by omega)).Edge := (cycleSpanGraph 4 (by omega)).eFY
      (∃ q : Fin 4 → ℤ, ∀ e, roundHalfUp (quarterlyMixedUnits e) (intSpanVal q e.1) = y5 e) ↔
        (-1000 : ℤ) ≤ y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ∧
        y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4) ≤ 998 := by
    intro y5 hy5 e1 e2 e3 e4 eF
    have hu1 : quarterlyMixedUnits e1 = 1000 := by
      simp [quarterlyMixedUnits, e1, cycleAtomicEdge]
    have hu2 : quarterlyMixedUnits e2 = 1000 := by
      simp [quarterlyMixedUnits, e2, cycleAtomicEdge]
    have hu3 : quarterlyMixedUnits e3 = 1 := by
      simp [quarterlyMixedUnits, e3, cycleAtomicEdge]
    have hu4 : quarterlyMixedUnits e4 = 1 := by
      simp [quarterlyMixedUnits, e4, cycleAtomicEdge]
    have huF : quarterlyMixedUnits eF = 1 := by
      simp [quarterlyMixedUnits, eF, SpanGraph.eFY]
    have hq_span : ∀ (q : Fin 4 → ℤ),
        intSpanVal q e1.1 = q 0 ∧ intSpanVal q e2.1 = q 1 ∧
        intSpanVal q e3.1 = q 2 ∧ intSpanVal q e4.1 = q 3 ∧
        intSpanVal q eF.1 = q 0 + q 1 + q 2 + q 3 := by
      intro q
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact intCumPotential_succ q 0
      · exact intCumPotential_succ q 1
      · exact intCumPotential_succ q 2
      · exact intCumPotential_succ q 3
      · simp [intSpanVal, intCumPotential, eF, SpanGraph.eFY, Fin.sum_univ_four]
    constructor
    · rintro ⟨q, hq⟩
      have h1 := (roundHalfUp_eq_iff _ (by omega) _ (hy5 e1) _).mp (hq e1)
      have h2 := (roundHalfUp_eq_iff _ (by omega) _ (hy5 e2) _).mp (hq e2)
      have h3 := (roundHalfUp_eq_iff _ (by omega) _ (hy5 e3) _).mp (hq e3)
      have h4 := (roundHalfUp_eq_iff _ (by omega) _ (hy5 e4) _).mp (hq e4)
      have hF := (roundHalfUp_eq_iff _ (by omega) _ (hy5 eF) _).mp (hq eF)
      obtain ⟨hs1, hs2, hs3, hs4, hsF⟩ := hq_span q
      rw [hu1, hs1] at h1; rw [hu2, hs2] at h2
      rw [hu3, hs3] at h3; rw [hu4, hs4] at h4; rw [huF, hsF] at hF
      omega
    · rintro ⟨hlo, hhi⟩
      set D : ℤ := y5 eF - (y5 e1 + y5 e2 + y5 e3 + y5 e4)
      set d1 : ℤ := D / 2
      set d2 : ℤ := D - d1
      have hd1_lo : -500 ≤ d1 := by omega
      have hd1_hi : d1 ≤ 499 := by omega
      have hd2_lo : -500 ≤ d2 := by omega
      have hd2_hi : d2 ≤ 499 := by omega
      let q : Fin 4 → ℤ := ![y5 e1 + d1, y5 e2 + d2, y5 e3, y5 e4]
      refine ⟨q, fun e => ?_⟩
      have he_cases : e = eF ∨ e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
        rcases e with ⟨p, hp⟩
        simp only [cycleSpanGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hp
        rcases hp with rfl | ⟨r, rfl⟩
        · exact Or.inl rfl
        · fin_cases r
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨hs1, hs2, hs3, hs4, hsF⟩ := hq_span q
      rcases he_cases with rfl | rfl | rfl | rfl | rfl
      · rw [roundHalfUp_eq_iff _ (by omega) _ (hy5 eF), huF, hsF]
        simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      · rw [roundHalfUp_eq_iff _ (by omega) _ (hy5 e1), hu1, hs1]
        simp only [q, Matrix.cons_val_zero]
        omega
      · rw [roundHalfUp_eq_iff _ (by omega) _ (hy5 e2), hu2, hs2]
        simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero]
        omega
      · rw [roundHalfUp_eq_iff _ (by omega) _ (hy5 e3), hu3, hs3]
        simp only [q, Matrix.cons_val]
        omega
      · rw [roundHalfUp_eq_iff _ (by omega) _ (hy5 e4), hu4, hs4]
        simp only [q, Matrix.cons_val]
        omega
  exact ⟨⟨roundHalfUp_ediv_eq_rat_floor, hiff1⟩, hpart2, hpart3⟩

/-! ### 3. Poincaré Total Unimodularity of Directed Incidence Matrix Transpose (Theorem 10(1)) -/

/-- Poincaré's theorem: any integer matrix whose every row has at most one `+1`, at most one `-1`,
and all other entries `0` is totally unimodular. -/
lemma isTotallyUnimodular_of_row_pm_one {R C : Type} [DecidableEq C] (M : Matrix R C ℤ)
    (hrow : ∀ r : R, ∃ p m : Option C, ∀ c : C,
      M r c = (if some c = p then (1 : ℤ) else 0) - (if some c = m then 1 else 0)) :
    IsTotallyUnimodular M := by
  intro k
  induction k with
  | zero =>
    intro rows cols
    simp [Matrix.det_isEmpty]
  | succ k ih =>
    intro rows cols
    set A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.submatrix M rows cols
    -- If `cols` is not injective, two columns of `A` coincide so `det A = 0`.
    by_cases hinj : Function.Injective cols
    · -- Every row `i` of `A` has entries in `{-1, 0, 1}`, at most one `+1`, and at most one `-1`.
      have hArow : ∀ i : Fin (k + 1),
          (∃ j : Fin (k + 1), ∀ j' : Fin (k + 1), A i j' = 0) ∨
          (∃ j₀ : Fin (k + 1), (A i j₀ = 1 ∨ A i j₀ = -1) ∧ ∀ j' ≠ j₀, A i j' = 0) ∨
          (∑ j : Fin (k + 1), A i j) = 0 := by
        intro i
        obtain ⟨p, m, hpm⟩ := hrow (rows i)
        have hcol : ∀ j : Fin (k + 1),
            A i j = (if some (cols j) = p then (1 : ℤ) else 0) -
              (if some (cols j) = m then 1 else 0) :=
          fun j => hpm (cols j)
        by_cases hpm_eq : p = m
        · left
          refine ⟨0, fun j' => ?_⟩
          rw [hcol j', hpm_eq, sub_self]
        · by_cases hexp : ∃ jp : Fin (k + 1), some (cols jp) = p
          · obtain ⟨jp, hjp⟩ := hexp
            by_cases hexm : ∃ jm : Fin (k + 1), some (cols jm) = m
            · obtain ⟨jm, hjm⟩ := hexm
              right; right
              have hsum_p : (∑ j : Fin (k + 1), if some (cols j) = p then (1 : ℤ) else 0) = 1 := by
                rw [Finset.sum_eq_single jp]
                · simp [hjp]
                · intro j _ hne
                  have : some (cols j) ≠ p := fun h => hne (hinj (Option.some.inj (h.trans hjp.symm)))
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ jp) h
              have hsum_m : (∑ j : Fin (k + 1), if some (cols j) = m then (1 : ℤ) else 0) = 1 := by
                rw [Finset.sum_eq_single jm]
                · simp [hjm]
                · intro j _ hne
                  have : some (cols j) ≠ m := fun h => hne (hinj (Option.some.inj (h.trans hjm.symm)))
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ jm) h
              simp_rw [hcol, Finset.sum_sub_distrib, hsum_p, hsum_m, sub_self]
            · push_neg at hexm
              right; left
              refine ⟨jp, Or.inl ?_, fun j' hj' => ?_⟩
              · rw [hcol jp, if_pos hjp, if_neg (hexm jp), sub_zero]
              · have hne : some (cols j') ≠ p := fun h => hj' (hinj (Option.some.inj (h.trans hjp.symm)))
                rw [hcol j', if_neg hne, if_neg (hexm j'), sub_self]
          · push_neg at hexp
            by_cases hexm : ∃ jm : Fin (k + 1), some (cols jm) = m
            · obtain ⟨jm, hjm⟩ := hexm
              right; left
              refine ⟨jm, Or.inr ?_, fun j' hj' => ?_⟩
              · rw [hcol jm, if_neg (hexp jm), if_pos hjm, zero_sub]
              · have hne : some (cols j') ≠ m := fun h => hj' (hinj (Option.some.inj (h.trans hjm.symm)))
                rw [hcol j', if_neg (hexp j'), if_neg hne, sub_self]
            · push Not at hexm
              left
              exact ⟨0, fun j' => by
                rw [hcol j', ite_eq_right_iff.mpr fun h => absurd h (hexp j'),
                  ite_eq_right_iff.mpr fun h => absurd h (hexm j'), sub_self]⟩
      -- Case split on whether some row is zero, some row has a single ±1, or all rows sum to 0
      by_cases hzero : ∃ i : Fin (k + 1), ∀ j : Fin (k + 1), A i j = 0
      · obtain ⟨i, hi⟩ := hzero
        have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hi
        simp [hdet]
      · by_cases hone : ∃ (i j₀ : Fin (k + 1)), (A i j₀ = 1 ∨ A i j₀ = -1) ∧ ∀ j' ≠ j₀, A i j' = 0
        · obtain ⟨i, j₀, hval, hoth⟩ := hone
          rw [Matrix.det_succ_row A i]
          rw [Finset.sum_eq_single j₀]
          · have hsub : A.submatrix i.succAbove j₀.succAbove =
                Matrix.submatrix M (rows ∘ i.succAbove) (cols ∘ j₀.succAbove) := rfl
            rw [hsub]
            have hminor := ih (rows ∘ i.succAbove) (cols ∘ j₀.succAbove)
            have hsign : (-1 : ℤ) ^ (i.val + j₀.val) = 1 ∨ (-1 : ℤ) ^ (i.val + j₀.val) = -1 :=
              neg_one_pow_eq_or ℤ (i.val + j₀.val)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hminor ⊢
            rcases hsign with hs | hs <;> rcases hval with hv | hv <;> rcases hminor with hm | hm | hm <;>
              simp [hs, hv, hm]
          · intro j _ hjne
            rw [hoth j hjne, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · -- Every row sums to 0, so `A.mulVec 1 = 0`, forcing `A.det = 0`!
          have hrowsum : ∀ i : Fin (k + 1), (∑ j : Fin (k + 1), A i j) = 0 := by
            intro i
            rcases hArow i with ⟨_, hz⟩ | ⟨j₀, hv, ho⟩ | hsum
            · exact absurd ⟨i, hz⟩ hzero
            · exact absurd ⟨i, j₀, hv, ho⟩ hone
            · exact hsum
          have hmul : A.mulVec (fun _ => (1 : ℤ)) = 0 := by
            ext i; simp [Matrix.mulVec, dotProduct, hrowsum i]
          have hdet0 : A.det = 0 := by
            have h1 := congr_fun (congr_arg (Matrix.mulVec A.adjugate) hmul) 0
            rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at h1
            simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one,
              Pi.zero_apply] at h1
            exact h1
          simp [hdet0]
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨j₁, j₂, hcol_eq, hjne⟩ := hinj
      have hdet0 : A.det = 0 :=
        Matrix.det_zero_of_column_eq hjne (fun i => by simp [A, hcol_eq])
      simp [hdet0]

private lemma nonnegFullConstraintMatrix_isTU {n : ℕ} (G : SpanGraph n) :
    IsTotallyUnimodular (nonnegFullConstraintMatrix G) := by
  apply isTotallyUnimodular_of_row_pm_one
  intro a
  refine ⟨some (nonnegRHUDst G a), some (nonnegRHUSrc G a), fun v => ?_⟩
  unfold nonnegFullConstraintMatrix
  simp only [Option.some.injEq, eq_comm]

lemma nonnegConstraintMatrix_isTU {n : ℕ} (G : SpanGraph n) :
    IsTotallyUnimodular (nonnegConstraintMatrix G) := by
  apply isTotallyUnimodular_of_row_pm_one
  intro a
  let optPos : Option (Fin n) :=
    if h : 0 < (nonnegRHUDst G a).val then some ⟨(nonnegRHUDst G a).val - 1, by omega⟩ else none
  let optNeg : Option (Fin n) :=
    if h : 0 < (nonnegRHUSrc G a).val then some ⟨(nonnegRHUSrc G a).val - 1, by omega⟩ else none
  refine ⟨optPos, optNeg, fun c => ?_⟩
  unfold nonnegConstraintMatrix
  have h1 : (nonnegRHUDst G a = c.succ) ↔ (some c = optPos) := by
    dsimp [optPos]
    split_ifs with hp
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_succ]; omega
    · simp only [reduceCtorEq, iff_false, Fin.ext_iff, Fin.val_succ]; omega
  have h2 : (nonnegRHUSrc G a = c.succ) ↔ (some c = optNeg) := by
    dsimp [optNeg]
    split_ifs with hp
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_succ]; omega
    · simp only [reduceCtorEq, iff_false, Fin.ext_iff, Fin.val_succ]; omega
  simp only [h1, h2]

/-! ### 4. Proof of Compared Theorem 10 -/

/-- Theorem 10 (Non-Negative Integer Flow Consistency & Failure Modes of Naive Sign-Gate Checking). -/
theorem nonneg_integer_consistency_and_sign_gate_failures
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (u : G.Edge → ℕ) (hu : ∀ e : G.Edge, 1 ≤ u e)
    (y : G.Edge → ℤ) (hy : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)) :
    (IsTotallyUnimodular (nonnegFullConstraintMatrix G) ∧
      IsTotallyUnimodular (nonnegConstraintMatrix G) ∧
      (∀ a k, nonnegConstraintMatrix G a k = nonnegFullConstraintMatrix G a k.succ) ∧
      ((∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
          ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔
        ¬ HasNegIntDirCycle (nonnegRHUSrc G) (nonnegRHUDst G) (nonnegRHUWeight u y))) ∧
    ((∀ h0 : ((0 : Fin (n + 1)),
        (⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩ : Fin (n + 1))) ∈ G.edges,
        (∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
          ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) →
        -((((u G.eFY - 1) / 2 : ℕ) : ℤ) +
            ((u ⟨(0, ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩), h0⟩ / 2 : ℕ) : ℤ)) ≤
          y G.eFY - y ⟨(0, ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one)⟩), h0⟩) ∧
      signGateFiveEdgeGraph.IsConnected ∧
      (let qFR : Fin 4 → ℤ := ![3400000, 3400000, 3400000, 200000];
        (∀ r : Fin 4, 0 ≤ qFR r) ∧
        ∀ e : signGateFiveEdgeGraph.Edge,
          roundHalfUp (signGateFalseRefusalUnits e) (intSpanVal qFR e.1) =
            signGateFalseRefusalObs e) ∧
      signGateFalseRefusalObs signGateFiveEdgeGraph.eFY -
        signGateFalseRefusalObs ⟨(0, 3), of_decide_eq_true rfl⟩ = -200000) ∧
    ((signGateCycleInconsistentObs signGateFiveEdgeGraph.eFY -
        signGateCycleInconsistentObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 5000 ∧
      (DirWalk.cons (src := nonnegRHUSrc signGateFiveEdgeGraph)
          (dst := nonnegRHUDst signGateFiveEdgeGraph)
          (Sum.inl (Sum.inl ⟨(0, 1), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inl (Sum.inl ⟨(1, 2), of_decide_eq_true rfl⟩)) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inl ⟨(2, 3), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
              (DirWalk.nil 0))))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateCycleInconsistentObs) = -7000 ∧
      ¬ ∃ q : Fin 4 → ℤ, ∀ e : signGateFiveEdgeGraph.Edge,
        roundHalfUp 1 (intSpanVal q e.1) = signGateCycleInconsistentObs e) ∧
      signGateMonoGraph.IsConnected ∧
      signGateMonoObs signGateMonoGraph.eFY -
        signGateMonoObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 1000000 ∧
      (let qMono : Fin 4 → ℤ := ![0, 1500000, -500000, 1000000];
        ∀ e : signGateMonoGraph.Edge,
          roundHalfUp 1 (intSpanVal qMono e.1) = signGateMonoObs e) ∧
      (DirWalk.cons (src := nonnegRHUSrc signGateMonoGraph)
          (dst := nonnegRHUDst signGateMonoGraph)
          (Sum.inl (Sum.inl ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inr ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 2), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.nil 0)))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateMonoObs) = -500000 ∧
      ¬ ∃ q : Fin 4 → ℤ, (∀ r : Fin 4, 0 ≤ q r) ∧
        ∀ e : signGateMonoGraph.Edge,
          roundHalfUp 1 (intSpanVal q e.1) = signGateMonoObs e) := by
  -- Part 1: non-negative consistency iff
  have hiff : (∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
      ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) ↔
      ¬ HasNegIntDirCycle (nonnegRHUSrc G) (nonnegRHUDst G) (nonnegRHUWeight u y) := by
    constructor
    · rintro ⟨q, hqnn, hq⟩ ⟨v, c, hlt⟩
      have hP : ∀ a : (G.Edge ⊕ G.Edge) ⊕ Fin n,
          intCumPotential q (nonnegRHUDst G a) - intCumPotential q (nonnegRHUSrc G a) ≤
            nonnegRHUWeight u y a := by
        intro a
        cases a with
        | inl b =>
          cases b with
          | inl e =>
            have h := (roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e) (intSpanVal q e.1)).mp (hq e)
            simp only [nonnegRHUDst, nonnegRHUSrc, bidirDst, bidirSrc, nonnegRHUWeight,
              rhuArcWeight, intSpanVal] at h ⊢
            omega
          | inr e =>
            have h := (roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e) (intSpanVal q e.1)).mp (hq e)
            simp only [nonnegRHUDst, nonnegRHUSrc, bidirDst, bidirSrc, nonnegRHUWeight,
              rhuArcWeight, intSpanVal] at h ⊢
            omega
        | inr r =>
          simp only [nonnegRHUDst, nonnegRHUSrc, nonnegRHUWeight]
          have hd := intCumPotential_succ q r
          have hnn := hqnn r
          omega
      have htel := potential_le_intWeight (nonnegRHUWeight u y) (intCumPotential q) hP c
      omega
    · intro hnoNeg
      have hreach : ∀ v : Fin (n + 1),
          Nonempty (DirWalk (nonnegRHUSrc G) (nonnegRHUDst G) 0 v) := by
        intro v
        obtain ⟨p⟩ := bidir_reachable_of_connected G hconn 0 v
        exact ⟨p.mapArcs Sum.inl (fun _ => rfl) (fun _ => rfl)⟩
      obtain ⟨P, hP0, hP⟩ := exists_int_potential_of_no_neg_cycle (nonnegRHUSrc G) (nonnegRHUDst G)
        (nonnegRHUWeight u y) 0 hreach hnoNeg
      refine ⟨fun r => P r.succ - P r.castSucc, fun r => ?_, fun e => ?_⟩
      · have hm := hP (Sum.inr r)
        simp only [nonnegRHUDst, nonnegRHUSrc, nonnegRHUWeight] at hm
        dsimp only
        omega
      · rw [roundHalfUp_eq_iff (u e) (hu e) (y e) (hy e)]
        have hspan : intSpanVal (fun r => P r.succ - P r.castSucc) e.1 = P e.1.2 - P e.1.1 := by
          unfold intSpanVal
          rw [intCumPotential_of_diffs P hP0 e.1.2, intCumPotential_of_diffs P hP0 e.1.1]
        rw [hspan]
        have hfwd := hP (Sum.inl (Sum.inl e))
        have hbwd := hP (Sum.inl (Sum.inr e))
        simp only [nonnegRHUDst, nonnegRHUSrc, bidirDst, bidirSrc, nonnegRHUWeight, rhuArcWeight] at hfwd hbwd
        omega
  -- Part 2a: necessary lower bound for negative difference
  have hnec : ∀ h0 : ((0 : Fin (n + 1)), (⟨n - 1, by omega⟩ : Fin (n + 1))) ∈ G.edges,
      (∃ q : Fin n → ℤ, (∀ r : Fin n, 0 ≤ q r) ∧
        ∀ e : G.Edge, roundHalfUp (u e) (intSpanVal q e.1) = y e) →
      -((((u G.eFY - 1) / 2 : ℕ) : ℤ) +
          ((u ⟨(0, ⟨n - 1, by omega⟩), h0⟩ / 2 : ℕ) : ℤ)) ≤
        y G.eFY - y ⟨(0, ⟨n - 1, by omega⟩), h0⟩ := by
    rintro h0 ⟨q, hqnn, hq⟩
    let e0 : G.Edge := ⟨(0, ⟨n - 1, by omega⟩), h0⟩
    have hFY := (roundHalfUp_eq_iff (u G.eFY) (hu G.eFY) (y G.eFY) (hy G.eFY) _).mp (hq G.eFY)
    have he0 := (roundHalfUp_eq_iff (u e0) (hu e0) (y e0) (hy e0) _).mp (hq e0)
    have hdiff : intSpanVal q G.eFY.1 - intSpanVal q e0.1 = q ⟨n - 1, by omega⟩ := by
      have h1 : intSpanVal q G.eFY.1 = intCumPotential q (Fin.last n) := by
        simp [intSpanVal, SpanGraph.eFY, intCumPotential_zero]
      have h2 : intSpanVal q e0.1 = intCumPotential q ⟨n - 1, by omega⟩ := by
        simp [intSpanVal, e0, intCumPotential_zero]
      rw [h1, h2]
      have hs := intCumPotential_succ q ⟨n - 1, by omega⟩
      have hlast : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
      have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
      rw [hlast, hcast] at hs
      exact hs
    have hnn := hqnn ⟨n - 1, by omega⟩
    change -((((u G.eFY - 1) / 2 : ℕ) : ℤ) + ((u e0 / 2 : ℕ) : ℤ)) ≤ y G.eFY - y e0
    omega
  -- Connectivity of the two quarterly witness graphs
  have hconn5 : signGateFiveEdgeGraph.IsConnected := by
    have h01 : UndirReachable (fun e : signGateFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 1 :=
      undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 1), by decide⟩ : signGateFiveEdgeGraph.Edge))
    have h12 : UndirReachable (fun e : signGateFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 1 2 :=
      undirReachable_edge _ _ (Finset.mem_univ (⟨(1, 2), by decide⟩ : signGateFiveEdgeGraph.Edge))
    have h23 : UndirReachable (fun e : signGateFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 2 3 :=
      undirReachable_edge _ _ (Finset.mem_univ (⟨(2, 3), by decide⟩ : signGateFiveEdgeGraph.Edge))
    have h04 : UndirReachable (fun e : signGateFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 4 :=
      undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 4), by decide⟩ : signGateFiveEdgeGraph.Edge))
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : signGateFiveEdgeGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact h01
      · exact undirReachable_trans h01 h12
      · exact undirReachable_trans (undirReachable_trans h01 h12) h23
      · exact h04
    intro a b
    exact undirReachable_trans (undirReachable_symm (h0v a)) (h0v b)
  have hconnMono : signGateMonoGraph.IsConnected := by
    have h0v : ∀ v : Fin 5, UndirReachable (fun e : signGateMonoGraph.Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 v := by
      intro v; fin_cases v
      · exact undirReachable_refl _ _ _ _
      · exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 1), by decide⟩ : signGateMonoGraph.Edge))
      · exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 2), by decide⟩ : signGateMonoGraph.Edge))
      · exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 3), by decide⟩ : signGateMonoGraph.Edge))
      · exact undirReachable_edge _ _ (Finset.mem_univ (⟨(0, 4), by decide⟩ : signGateMonoGraph.Edge))
    intro a b
    exact undirReachable_trans (undirReachable_symm (h0v a)) (h0v b)
  -- Witness 2: false refusal (explicit witness `qFR = ![3400000, 3400000, 3400000, 200000]`)
  have hfr_wit :
      (let qFR : Fin 4 → ℤ := ![3400000, 3400000, 3400000, 200000];
        (∀ r : Fin 4, 0 ≤ qFR r) ∧
        ∀ e : signGateFiveEdgeGraph.Edge,
          roundHalfUp (signGateFalseRefusalUnits e) (intSpanVal qFR e.1) =
            signGateFalseRefusalObs e) := by
    refine ⟨fun r => by fin_cases r <;> decide, fun e => ?_⟩
    rcases e with ⟨p, hp⟩
    fin_cases hp <;> decide
  have hfr_diff : signGateFalseRefusalObs signGateFiveEdgeGraph.eFY -
      signGateFalseRefusalObs ⟨(0, 3), of_decide_eq_true rfl⟩ = -200000 := by decide
  -- Witness 3a: cycle inconsistency (explicit closed walk `0 → 1 → 2 → 3 → 0`)
  have hci_diff : signGateCycleInconsistentObs signGateFiveEdgeGraph.eFY -
      signGateCycleInconsistentObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 5000 := by decide
  have hci_cyc :
      (DirWalk.cons (src := nonnegRHUSrc signGateFiveEdgeGraph)
          (dst := nonnegRHUDst signGateFiveEdgeGraph)
          (Sum.inl (Sum.inl ⟨(0, 1), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inl (Sum.inl ⟨(1, 2), of_decide_eq_true rfl⟩)) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inl ⟨(2, 3), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
              (DirWalk.nil 0))))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateCycleInconsistentObs) = -7000 := by decide
  have hci_infeas : ¬ ∃ q : Fin 4 → ℤ, ∀ e : signGateFiveEdgeGraph.Edge,
      roundHalfUp 1 (intSpanVal q e.1) = signGateCycleInconsistentObs e := by
    rintro ⟨q, hq⟩
    have h01 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(0, 1), by decide⟩)
    have h12 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(1, 2), by decide⟩)
    have h23 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(2, 3), by decide⟩)
    have h03 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(0, 3), by decide⟩)
    simp only [signGateCycleInconsistentObs, intSpanVal, intCumPotential,
      Fin.sum_univ_four] at h01 h12 h23 h03
    norm_num at h01 h12 h23 h03
    omega
  -- Witness 3b: monotonicity inconsistency (explicit witness `qMono` and closed walk `0 → 3 → 2 → 0`)
  have hmo_diff : signGateMonoObs signGateMonoGraph.eFY -
      signGateMonoObs ⟨(0, 3), of_decide_eq_true rfl⟩ = 1000000 := by decide
  have hmo_signed :
      (let qMono : Fin 4 → ℤ := ![0, 1500000, -500000, 1000000];
        ∀ e : signGateMonoGraph.Edge,
          roundHalfUp 1 (intSpanVal qMono e.1) = signGateMonoObs e) := by
    intro qMono e
    rcases e with ⟨p, hp⟩
    fin_cases hp <;> decide
  have hmo_cyc :
      (DirWalk.cons (src := nonnegRHUSrc signGateMonoGraph)
          (dst := nonnegRHUDst signGateMonoGraph)
          (Sum.inl (Sum.inl ⟨(0, 3), of_decide_eq_true rfl⟩)) rfl rfl
        (DirWalk.cons (Sum.inr ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩) rfl rfl
          (DirWalk.cons (Sum.inl (Sum.inr ⟨(0, 2), of_decide_eq_true rfl⟩)) rfl rfl
            (DirWalk.nil 0)))).intWeight
        (nonnegRHUWeight (fun _e => 1) signGateMonoObs) = -500000 := by decide
  have hmo_infeas : ¬ ∃ q : Fin 4 → ℤ, (∀ r : Fin 4, 0 ≤ q r) ∧
      ∀ e : signGateMonoGraph.Edge, roundHalfUp 1 (intSpanVal q e.1) = signGateMonoObs e := by
    rintro ⟨q, hnn, hq⟩
    have h02 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(0, 2), by decide⟩)
    have h03 := (roundHalfUp_eq_iff 1 (by omega) _ (one_dvd _) _).mp (hq ⟨(0, 3), by decide⟩)
    have hq2 := hnn 2
    simp only [signGateMonoObs, intSpanVal, intCumPotential, Fin.sum_univ_four] at h02 h03
    norm_num at h02 h03
    omega
  exact ⟨⟨nonnegFullConstraintMatrix_isTU G, nonnegConstraintMatrix_isTU G, fun _ _ => rfl, hiff⟩,
    ⟨hnec, hconn5, hfr_wit, hfr_diff⟩,
    ⟨⟨hci_diff, hci_cyc, hci_infeas⟩, hconnMono, hmo_diff, hmo_signed, hmo_cyc, hmo_infeas⟩⟩

end IntervalFlowRoundingGap
