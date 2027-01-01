/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Walks, Shortest Paths, Bellman-Ford Potentials, and Unit Flows
(`IntervalFlowRoundingGap.Paths`)

Pure-kernel graph-walk and shortest-path infrastructure for Theorems 1–10:
1. `DirWalk` concatenation, mapping, vertex support, and cycle-removal shortening under
   no-negative-cycle hypotheses (both real and integer weights).
2. Finite Bellman-Ford dynamic programming (`dirDistLe`, `intDirDistLe`) proving exact attainment
   and triangle inequality for `dirDist` and `undirDistOn`, plus existence of integer potentials.
3. Undirected walk reversal, walk-induced unit flows (`undirWalkFlow`), and potential-telescoping
   dual lower bounds (`unitFlow_potential_sum`, `undirDistOn_le_unitFlow_weightedL1`).
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Directed Walks, Support, and Cycle Removal -/

/-- Number of arcs in a directed walk. -/
def DirWalk.length {V A : Type} {src dst : A → V} {u v : V} : DirWalk src dst u v → ℕ
  | .nil _ => 0
  | .cons _ _ _ rest => rest.length + 1

/-- Concatenation of directed walks. -/
def DirWalk.append {V A : Type} {src dst : A → V} {u v w : V} :
    DirWalk src dst u v → DirWalk src dst v w → DirWalk src dst u w
  | .nil _, q => q
  | .cons a hs hd rest, q => .cons a hs hd (rest.append q)

/-- Sequence of vertices visited by a directed walk (length = `walk.length + 1`). -/
def DirWalk.support {V A : Type} {src dst : A → V} {u v : V} : DirWalk src dst u v → List V
  | .nil x => [x]
  | .cons (u := x) _ _ _ rest => x :: rest.support

/-- Map a directed walk along an arc homomorphism preserving endpoints. -/
def DirWalk.mapArcs {V A B : Type} {srcA dstA : A → V} {srcB dstB : B → V}
    (f : A → B) (hfSrc : ∀ a, srcB (f a) = srcA a) (hfDst : ∀ a, dstB (f a) = dstA a)
    {u v : V} : DirWalk srcA dstA u v → DirWalk srcB dstB u v
  | .nil x => .nil x
  | .cons a hs hd rest => .cons (f a) (by rw [hfSrc, hs]) (by rw [hfDst, hd])
      (rest.mapArcs f hfSrc hfDst)

/-- Map a directed walk along both a vertex map and an arc map. -/
def DirWalk.map {V W A B : Type} {srcA dstA : A → V} {srcB dstB : B → W}
    (fv : V → W) (fa : A → B)
    (hSrc : ∀ a, srcB (fa a) = fv (srcA a)) (hDst : ∀ a, dstB (fa a) = fv (dstA a))
    {u v : V} : DirWalk srcA dstA u v → DirWalk srcB dstB (fv u) (fv v)
  | .nil x => .nil (fv x)
  | .cons a hs hd rest => .cons (fa a) (by rw [hSrc, hs]) (by rw [hDst, hd])
      (rest.map fv fa hSrc hDst)

lemma DirWalk.length_append {V A : Type} {src dst : A → V} {u v w : V}
    (p : DirWalk src dst u v) (q : DirWalk src dst v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [DirWalk.append, DirWalk.length]
  | cons a hs hd rest ih => simp [DirWalk.append, DirWalk.length, ih]; omega

lemma DirWalk.weight_append {V A : Type} {src dst : A → V} (w : A → ℝ) {u v z : V}
    (p : DirWalk src dst u v) (q : DirWalk src dst v z) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil _ => simp [DirWalk.append, DirWalk.weight]
  | cons a hs hd rest ih => simp [DirWalk.append, DirWalk.weight, ih, add_assoc]

lemma DirWalk.intWeight_append {V A : Type} {src dst : A → V} (w : A → ℤ) {u v z : V}
    (p : DirWalk src dst u v) (q : DirWalk src dst v z) :
    (p.append q).intWeight w = p.intWeight w + q.intWeight w := by
  induction p with
  | nil _ => simp [DirWalk.append, DirWalk.intWeight]
  | cons a hs hd rest ih => simp [DirWalk.append, DirWalk.intWeight, ih, add_assoc]

lemma DirWalk.arcs_append {V A : Type} {src dst : A → V} {u v z : V}
    (p : DirWalk src dst u v) (q : DirWalk src dst v z) :
    (p.append q).arcs = p.arcs ++ q.arcs := by
  induction p with
  | nil _ => simp [DirWalk.append, DirWalk.arcs]
  | cons a hs hd rest ih => simp [DirWalk.append, DirWalk.arcs, ih]

lemma DirWalk.weight_mapArcs {V A B : Type} {srcA dstA : A → V} {srcB dstB : B → V}
    (f : A → B) (hfSrc : ∀ a, srcB (f a) = srcA a) (hfDst : ∀ a, dstB (f a) = dstA a)
    (wB : B → ℝ) {u v : V} (p : DirWalk srcA dstA u v) :
    (p.mapArcs f hfSrc hfDst).weight wB = p.weight (wB ∘ f) := by
  induction p with
  | nil _ => rfl
  | cons a hs hd rest ih => simp [DirWalk.mapArcs, DirWalk.weight, ih]

lemma DirWalk.support_length {V A : Type} {src dst : A → V} {u v : V}
    (p : DirWalk src dst u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ rest ih => simp [DirWalk.support, DirWalk.length, ih]

lemma DirWalk.mem_support_start {V A : Type} {src dst : A → V} {u v : V}
    (p : DirWalk src dst u v) : u ∈ p.support := by
  cases p <;> simp [DirWalk.support]

/-- Split a directed walk at any vertex appearing in its support. -/
lemma DirWalk.exists_splitAt {V A : Type} [DecidableEq V] {src dst : A → V} {u v : V}
    (p : DirWalk src dst u v) (x : V) (hx : x ∈ p.support) :
    ∃ (p₁ : DirWalk src dst u x) (p₂ : DirWalk src dst x v),
      p₁.length + p₂.length = p.length ∧
      (∀ w : A → ℝ, p₁.weight w + p₂.weight w = p.weight w) ∧
      (∀ w : A → ℤ, p₁.intWeight w + p₂.intWeight w = p.intWeight w) := by
  induction p with
  | nil y =>
    simp only [DirWalk.support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil x, .nil x, rfl,
      fun _ => by simp [DirWalk.weight], fun _ => by simp [DirWalk.intWeight]⟩
  | @cons u' v' w' a hs hd rest ih =>
    by_cases hux : x = u'
    · subst hux
      exact ⟨.nil x, .cons a hs hd rest, by simp [DirWalk.length],
        fun _ => by simp [DirWalk.weight], fun _ => by simp [DirWalk.intWeight]⟩
    · simp only [DirWalk.support, List.mem_cons] at hx
      have hx' : x ∈ rest.support := hx.resolve_left hux
      obtain ⟨q₁, q₂, hlen, hw, hiw⟩ := ih hx'
      refine ⟨.cons a hs hd q₁, q₂, ?_, ?_, ?_⟩
      · simp only [DirWalk.length]; omega
      · intro w; simp only [DirWalk.weight]; linarith [hw w]
      · intro w; simp only [DirWalk.intWeight]; linarith [hiw w]

private lemma DirWalk.shorten_step_real {V A : Type} [DecidableEq V] {src dst : A → V}
    (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w) {u v : V}
    (p : DirWalk src dst u v) (hnd : ¬ p.support.Nodup) :
    ∃ p' : DirWalk src dst u v, p'.length < p.length ∧ p'.weight w ≤ p.weight w := by
  induction p with
  | nil x => exact absurd (List.nodup_singleton x) hnd
  | @cons u' v' w' a hs hd rest ihp =>
    simp only [DirWalk.support, List.nodup_cons] at hnd
    by_cases hmem : u' ∈ rest.support
    · obtain ⟨c, q₂, hlen_s, hws, _⟩ := rest.exists_splitAt u' hmem
      let cyc : DirWalk src dst u' u' := .cons a hs hd c
      have hcyc_nn : 0 ≤ cyc.weight w := by
        by_contra hlt
        push Not at hlt
        exact hnoNeg ⟨u', cyc, hlt⟩
      refine ⟨q₂, ?_, ?_⟩
      · simp only [DirWalk.length]; omega
      · have hsum := hws w
        have hcycw : cyc.weight w = w a + c.weight w := rfl
        have hpw : (DirWalk.cons a hs hd rest).weight w = w a + rest.weight w := rfl
        linarith
    · have hnd_rest : ¬ rest.support.Nodup := fun h => hnd ⟨hmem, h⟩
      obtain ⟨rest', hlt, hw'⟩ := ihp hnd_rest
      refine ⟨.cons a hs hd rest', ?_, ?_⟩
      · simp only [DirWalk.length]; omega
      · simp only [DirWalk.weight]; linarith

lemma DirWalk.exists_simple_le_weight {V A : Type} [DecidableEq V] {src dst : A → V}
    (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w) {u v : V}
    (p : DirWalk src dst u v) :
    ∃ q : DirWalk src dst u v, q.support.Nodup ∧ q.weight w ≤ p.weight w := by
  suffices ∀ n : ℕ, ∀ (p : DirWalk src dst u v), p.length ≤ n →
      ∃ q : DirWalk src dst u v, q.support.Nodup ∧ q.weight w ≤ p.weight w from
    this p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hlen
    cases p with
    | nil => exact ⟨.nil u, List.nodup_singleton u, le_rfl⟩
    | cons _ _ _ _ => simp [DirWalk.length] at hlen
  | succ n ih =>
    intro p hlen
    by_cases hnd : p.support.Nodup
    · exact ⟨p, hnd, le_rfl⟩
    · obtain ⟨p', hlt, hwp'⟩ := p.shorten_step_real w hnoNeg hnd
      obtain ⟨q, hqnd, hqw⟩ := ih p' (by omega)
      exact ⟨q, hqnd, hqw.trans hwp'⟩

private lemma DirWalk.shorten_step_int {V A : Type} [DecidableEq V] {src dst : A → V}
    (w : A → ℤ) (hnoNeg : ¬ HasNegIntDirCycle src dst w) {u v : V}
    (p : DirWalk src dst u v) (hnd : ¬ p.support.Nodup) :
    ∃ p' : DirWalk src dst u v, p'.length < p.length ∧ p'.intWeight w ≤ p.intWeight w := by
  induction p with
  | nil x => exact absurd (List.nodup_singleton x) hnd
  | @cons u' v' w' a hs hd rest ihp =>
    simp only [DirWalk.support, List.nodup_cons] at hnd
    by_cases hmem : u' ∈ rest.support
    · obtain ⟨c, q₂, hlen_s, _, hiws⟩ := rest.exists_splitAt u' hmem
      let cyc : DirWalk src dst u' u' := .cons a hs hd c
      have hcyc_nn : 0 ≤ cyc.intWeight w := by
        by_contra hlt
        push Not at hlt
        exact hnoNeg ⟨u', cyc, hlt⟩
      refine ⟨q₂, ?_, ?_⟩
      · simp only [DirWalk.length]; omega
      · have hsum := hiws w
        have hcycw : cyc.intWeight w = w a + c.intWeight w := rfl
        have hpw : (DirWalk.cons a hs hd rest).intWeight w = w a + rest.intWeight w := rfl
        omega
    · have hnd_rest : ¬ rest.support.Nodup := fun h => hnd ⟨hmem, h⟩
      obtain ⟨rest', hlt, hw'⟩ := ihp hnd_rest
      refine ⟨.cons a hs hd rest', ?_, ?_⟩
      · simp only [DirWalk.length]; omega
      · simp only [DirWalk.intWeight]; omega

lemma DirWalk.exists_simple_le_intWeight {V A : Type} [DecidableEq V] {src dst : A → V}
    (w : A → ℤ) (hnoNeg : ¬ HasNegIntDirCycle src dst w) {u v : V}
    (p : DirWalk src dst u v) :
    ∃ q : DirWalk src dst u v, q.support.Nodup ∧ q.intWeight w ≤ p.intWeight w := by
  suffices ∀ n : ℕ, ∀ (p : DirWalk src dst u v), p.length ≤ n →
      ∃ q : DirWalk src dst u v, q.support.Nodup ∧ q.intWeight w ≤ p.intWeight w from
    this p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hlen
    cases p with
    | nil => exact ⟨.nil u, List.nodup_singleton u, le_rfl⟩
    | cons _ _ _ _ => simp [DirWalk.length] at hlen
  | succ n ih =>
    intro p hlen
    by_cases hnd : p.support.Nodup
    · exact ⟨p, hnd, le_rfl⟩
    · obtain ⟨p', hlt, hwp'⟩ := p.shorten_step_int w hnoNeg hnd
      obtain ⟨q, hqnd, hqw⟩ := ih p' (by omega)
      exact ⟨q, hqnd, hqw.trans hwp'⟩

lemma DirWalk.length_lt_card_of_nodup {V A : Type} [Fintype V] {src dst : A → V} {u v : V}
    (p : DirWalk src dst u v) (hnd : p.support.Nodup) : p.length < Fintype.card V := by
  have h1 : p.support.length ≤ Fintype.card V := hnd.length_le_card
  rw [p.support_length] at h1
  omega

/-! ### 2. Bellman-Ford DP and Exact Attainment of `dirDist` -/

/-- Minimum real weight of a directed walk from `u` to `v` of length at most `k`, or `⊤` if none. -/
noncomputable def dirDistLe {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) : ℕ → V → V → WithTop ℝ
  | 0, u, v => if u = v then (0 : ℝ) else ⊤
  | k + 1, u, v =>
    min (dirDistLe src dst w k u v)
      (Finset.univ.inf fun a : A =>
        if dst a = v then dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) else ⊤)

lemma dirDistLe_mono_le {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u v : V) :
    dirDistLe src dst w k₂ u v ≤ dirDistLe src dst w k₁ u v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

lemma dirDistLe_step {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (k : ℕ) (u : V) (a : A) :
    dirDistLe src dst w (k + 1) u (dst a) ≤
      dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) := by
  calc dirDistLe src dst w (k + 1) u (dst a)
      ≤ Finset.univ.inf (fun b : A =>
          if dst b = dst a then dirDistLe src dst w k u (src b) + (w b : WithTop ℝ) else ⊤) :=
        min_le_right _ _
    _ ≤ (if dst a = dst a then dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) else ⊤) :=
        Finset.inf_le (Finset.mem_univ a)
    _ = dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) := by simp

private lemma dirDistLe_le_weight_aux {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) {u v : V} (p : DirWalk src dst u v) :
    ∀ k : ℕ, p.length ≤ k → dirDistLe src dst w k u v ≤ (p.weight w : WithTop ℝ) := by
  have hgen : ∀ (x : V) {y z : V} (q : DirWalk src dst y z) (k : ℕ),
      dirDistLe src dst w (k + q.length) x z ≤
        dirDistLe src dst w k x y + (q.weight w : WithTop ℝ) := by
    intro x y z q
    induction q with
    | nil y => intro k; simp [DirWalk.length, DirWalk.weight]
    | @cons y₁ y₂ z₁ a hs hd rest ih =>
      intro k
      have h1 := ih (k + 1)
      have hstep := dirDistLe_step src dst w k x a
      rw [hs, hd] at hstep
      have hlen : k + (DirWalk.cons a hs hd rest).length = k + 1 + rest.length := by
        simp [DirWalk.length]; omega
      rw [hlen]
      calc dirDistLe src dst w (k + 1 + rest.length) x z₁
          ≤ dirDistLe src dst w (k + 1) x y₂ + (rest.weight w : WithTop ℝ) := h1
        _ ≤ (dirDistLe src dst w k x y₁ + (w a : WithTop ℝ)) + (rest.weight w : WithTop ℝ) :=
            add_le_add hstep le_rfl
        _ = dirDistLe src dst w k x y₁ + ((DirWalk.cons a hs hd rest).weight w : WithTop ℝ) := by
            simp [DirWalk.weight, WithTop.coe_add, add_assoc]
  intro k hk
  have h0 := hgen u p 0
  simp only [zero_add, dirDistLe, ↓reduceIte, WithTop.coe_zero, zero_add] at h0
  exact (dirDistLe_mono_le src dst w hk u v).trans h0

private lemma dirDistLe_attained {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (k : ℕ) (u v : V) (d : ℝ)
    (heq : dirDistLe src dst w k u v = (d : WithTop ℝ)) :
    ∃ p : DirWalk src dst u v, p.length ≤ k ∧ p.weight w = d := by
  induction k generalizing v d with
  | zero =>
    simp only [dirDistLe] at heq
    split_ifs at heq with huv
    · subst huv
      have hd : d = 0 := by exact_mod_cast heq.symm
      exact ⟨.nil u, le_rfl, by simp [DirWalk.weight, hd]⟩
    · exact absurd heq WithTop.top_ne_coe
  | succ k ih =>
    simp only [dirDistLe] at heq
    rcases min_cases (dirDistLe src dst w k u v)
      (Finset.univ.inf fun a : A =>
        if dst a = v then dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) else ⊤) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at heq
      obtain ⟨p, hlen, hpw⟩ := ih v d heq
      exact ⟨p, Nat.le_succ_of_le hlen, hpw⟩
    · rw [hmin] at heq
      by_cases hA : (Finset.univ : Finset A).Nonempty
      · obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset A) hA
          (fun a : A => if dst a = v then dirDistLe src dst w k u (src a) + (w a : WithTop ℝ) else ⊤)
        rw [haeq] at heq
        split_ifs at heq with hdst
        · cases hprev : dirDistLe src dst w k u (src a) with
          | top => rw [hprev, WithTop.top_add] at heq; exact absurd heq WithTop.top_ne_coe
          | coe d' =>
            rw [hprev, ← WithTop.coe_add] at heq
            have hd : d' + w a = d := WithTop.coe_injective heq
            obtain ⟨p, hlen, hpw⟩ := ih (src a) d' hprev
            refine ⟨p.append (.cons a rfl hdst (.nil v)), ?_, ?_⟩
            · rw [DirWalk.length_append]; simp [DirWalk.length]; omega
            · rw [DirWalk.weight_append]; simp [DirWalk.weight, hpw, hd]
        · exact absurd heq WithTop.top_ne_coe
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.inf_empty] at heq
        exact absurd heq WithTop.top_ne_coe

/-- Under no negative directed cycles, if `v` is reachable from `u`, then `dirDist` is attained by
a simple walk and satisfies `dirDist u v ≤ p.weight w` for every walk `p : u → v`. -/
theorem dirDist_attained {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w)
    {u v : V} (hreach : Nonempty (DirWalk src dst u v)) :
    (∃ q : DirWalk src dst u v, q.support.Nodup ∧ q.weight w = dirDist src dst w u v) ∧
    (∀ p : DirWalk src dst u v, dirDist src dst w u v ≤ p.weight w) := by
  obtain ⟨p0⟩ := hreach
  obtain ⟨q0, hq0nd, _⟩ := p0.exists_simple_le_weight w hnoNeg
  have hVpos : 1 ≤ Fintype.card V := by
    have := q0.length_lt_card_of_nodup hq0nd; omega
  set N := Fintype.card V - 1
  have hle0 : dirDistLe src dst w N u v ≤ (q0.weight w : WithTop ℝ) :=
    dirDistLe_le_weight_aux src dst w q0 N (by
      have := q0.length_lt_card_of_nodup hq0nd; omega)
  have hne_top : dirDistLe src dst w N u v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle0
  cases hval : dirDistLe src dst w N u v with
  | top => exact absurd hval hne_top
  | coe d =>
    obtain ⟨qstar, _, hqstar_w⟩ := dirDistLe_attained src dst w N u v d hval
    obtain ⟨qsim, hqsim_nd, hqsim_le⟩ := qstar.exists_simple_le_weight w hnoNeg
    have hall_ge : ∀ p : DirWalk src dst u v, d ≤ p.weight w := by
      intro p
      obtain ⟨q, hqnd, hqle⟩ := p.exists_simple_le_weight w hnoNeg
      have hlen : q.length ≤ N := by
        have := q.length_lt_card_of_nodup hqnd; omega
      have h1 := dirDistLe_le_weight_aux src dst w q N hlen
      rw [hval] at h1
      have h2 : d ≤ q.weight w := WithTop.coe_le_coe.mp h1
      exact h2.trans hqle
    have hqsim_eq : qsim.weight w = d := le_antisymm (hqsim_le.trans hqstar_w.le) (hall_ge qsim)
    have hbdd : BddBelow {x : ℝ | ∃ p : DirWalk src dst u v, p.weight w = x} :=
      ⟨d, fun x ⟨p, hp⟩ => hp ▸ hall_ge p⟩
    have hne : ({x : ℝ | ∃ p : DirWalk src dst u v, p.weight w = x}).Nonempty :=
      ⟨qsim.weight w, qsim, rfl⟩
    have hsInf : dirDist src dst w u v = d := by
      unfold dirDist
      apply le_antisymm
      · exact csInf_le hbdd ⟨qsim, hqsim_eq⟩
      · exact le_csInf hne (fun x ⟨p, hp⟩ => hp ▸ hall_ge p)
    rw [hsInf]
    exact ⟨⟨qsim, hqsim_nd, hqsim_eq⟩, hall_ge⟩

lemma dirDist_le_weight {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w)
    {u v : V} (p : DirWalk src dst u v) :
    dirDist src dst w u v ≤ p.weight w :=
  (dirDist_attained src dst w hnoNeg ⟨p⟩).2 p

lemma dirDist_self {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w) (u : V) :
    dirDist src dst w u u = 0 := by
  apply le_antisymm
  · exact (dirDist_le_weight src dst w hnoNeg (.nil u)).trans (by simp [DirWalk.weight])
  · obtain ⟨q, _, hqw⟩ := (dirDist_attained src dst w hnoNeg ⟨.nil u⟩).1
    rw [← hqw]
    by_contra hlt
    push Not at hlt
    exact hnoNeg ⟨u, q, hlt⟩

lemma dirDist_triangle {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℝ) (hnoNeg : ¬ HasNegDirCycle src dst w)
    {u : V} (a : A) (hreach : Nonempty (DirWalk src dst u (src a))) :
    dirDist src dst w u (dst a) ≤ dirDist src dst w u (src a) + w a := by
  obtain ⟨q, _, hqw⟩ := (dirDist_attained src dst w hnoNeg hreach).1
  have hle := dirDist_le_weight src dst w hnoNeg (q.append (.cons a rfl rfl (.nil (dst a))))
  rw [DirWalk.weight_append] at hle
  simp only [DirWalk.weight, add_zero] at hle
  linarith

/-! ### 3. Integer Bellman-Ford Potentials (Theorems 9–10) -/

/-- Minimum integer weight of a directed walk from `u` to `v` of length at most `k`, or `⊤`. -/
noncomputable def intDirDistLe {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) : ℕ → V → V → WithTop ℤ
  | 0, u, v => if u = v then (0 : ℤ) else ⊤
  | k + 1, u, v =>
    min (intDirDistLe src dst w k u v)
      (Finset.univ.inf fun a : A =>
        if dst a = v then intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) else ⊤)

private lemma intDirDistLe_mono_le {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u v : V) :
    intDirDistLe src dst w k₂ u v ≤ intDirDistLe src dst w k₁ u v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

private lemma intDirDistLe_step {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) (k : ℕ) (u : V) (a : A) :
    intDirDistLe src dst w (k + 1) u (dst a) ≤
      intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) := by
  calc intDirDistLe src dst w (k + 1) u (dst a)
      ≤ Finset.univ.inf (fun b : A =>
          if dst b = dst a then intDirDistLe src dst w k u (src b) + (w b : WithTop ℤ) else ⊤) :=
        min_le_right _ _
    _ ≤ (if dst a = dst a then intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) else ⊤) :=
        Finset.inf_le (Finset.mem_univ a)
    _ = intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) := by simp

private lemma intDirDistLe_le_weight_aux {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) {u v : V} (p : DirWalk src dst u v) :
    ∀ k : ℕ, p.length ≤ k → intDirDistLe src dst w k u v ≤ (p.intWeight w : WithTop ℤ) := by
  have hgen : ∀ (x : V) {y z : V} (q : DirWalk src dst y z) (k : ℕ),
      intDirDistLe src dst w (k + q.length) x z ≤
        intDirDistLe src dst w k x y + (q.intWeight w : WithTop ℤ) := by
    intro x y z q
    induction q with
    | nil y => intro k; simp [DirWalk.length, DirWalk.intWeight]
    | @cons y₁ y₂ z₁ a hs hd rest ih =>
      intro k
      have h1 := ih (k + 1)
      have hstep := intDirDistLe_step src dst w k x a
      rw [hs, hd] at hstep
      have hlen : k + (DirWalk.cons a hs hd rest).length = k + 1 + rest.length := by
        simp [DirWalk.length]; omega
      rw [hlen]
      calc intDirDistLe src dst w (k + 1 + rest.length) x z₁
          ≤ intDirDistLe src dst w (k + 1) x y₂ + (rest.intWeight w : WithTop ℤ) := h1
        _ ≤ (intDirDistLe src dst w k x y₁ + (w a : WithTop ℤ)) + (rest.intWeight w : WithTop ℤ) :=
            add_le_add hstep le_rfl
        _ = intDirDistLe src dst w k x y₁ + ((DirWalk.cons a hs hd rest).intWeight w : WithTop ℤ) := by
            simp [DirWalk.intWeight, WithTop.coe_add, add_assoc]
  intro k hk
  have h0 := hgen u p 0
  simp only [zero_add, intDirDistLe, ↓reduceIte, WithTop.coe_zero, zero_add] at h0
  exact (intDirDistLe_mono_le src dst w hk u v).trans h0

private lemma intDirDistLe_attained {V A : Type} [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) (k : ℕ) (u v : V) (d : ℤ)
    (heq : intDirDistLe src dst w k u v = (d : WithTop ℤ)) :
    ∃ p : DirWalk src dst u v, p.length ≤ k ∧ p.intWeight w = d := by
  induction k generalizing v d with
  | zero =>
    simp only [intDirDistLe] at heq
    split_ifs at heq with huv
    · subst huv
      have hd : d = 0 := by exact_mod_cast heq.symm
      exact ⟨.nil u, le_rfl, by simp [DirWalk.intWeight, hd]⟩
    · exact absurd heq WithTop.top_ne_coe
  | succ k ih =>
    simp only [intDirDistLe] at heq
    rcases min_cases (intDirDistLe src dst w k u v)
      (Finset.univ.inf fun a : A =>
        if dst a = v then intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) else ⊤) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at heq
      obtain ⟨p, hlen, hpw⟩ := ih v d heq
      exact ⟨p, Nat.le_succ_of_le hlen, hpw⟩
    · rw [hmin] at heq
      by_cases hA : (Finset.univ : Finset A).Nonempty
      · obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset A) hA
          (fun a : A =>
            if dst a = v then intDirDistLe src dst w k u (src a) + (w a : WithTop ℤ) else ⊤)
        rw [haeq] at heq
        split_ifs at heq with hdst
        · cases hprev : intDirDistLe src dst w k u (src a) with
          | top => rw [hprev, WithTop.top_add] at heq; exact absurd heq WithTop.top_ne_coe
          | coe d' =>
            rw [hprev, ← WithTop.coe_add] at heq
            have hd : d' + w a = d := WithTop.coe_injective heq
            obtain ⟨p, hlen, hpw⟩ := ih (src a) d' hprev
            refine ⟨p.append (.cons a rfl hdst (.nil v)), ?_, ?_⟩
            · rw [DirWalk.length_append]; simp [DirWalk.length]; omega
            · rw [DirWalk.intWeight_append]; simp [DirWalk.intWeight, hpw, hd]
        · exact absurd heq WithTop.top_ne_coe
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.inf_empty] at heq
        exact absurd heq WithTop.top_ne_coe

/-- Existence of an integer difference-constraint potential `P : V → ℤ` with `P r₀ = 0` and
`P (dst a) - P (src a) ≤ w a` whenever all vertices are reachable from `r₀` and no negative
directed cycle exists. -/
theorem exists_int_potential_of_no_neg_cycle {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src dst : A → V) (w : A → ℤ) (r₀ : V)
    (hreach : ∀ v : V, Nonempty (DirWalk src dst r₀ v))
    (hnoNeg : ¬ HasNegIntDirCycle src dst w) :
    ∃ P : V → ℤ, P r₀ = 0 ∧ ∀ a : A, P (dst a) - P (src a) ≤ w a := by
  set N := Fintype.card V - 1
  have hfin : ∀ v : V, ∃ d : ℤ, intDirDistLe src dst w N r₀ v = (d : WithTop ℤ) := by
    intro v
    obtain ⟨p0⟩ := hreach v
    obtain ⟨q0, hq0nd, _⟩ := p0.exists_simple_le_intWeight w hnoNeg
    have hlen : q0.length ≤ N := by
      have := q0.length_lt_card_of_nodup hq0nd; omega
    have hle := intDirDistLe_le_weight_aux src dst w q0 N hlen
    have hne : intDirDistLe src dst w N r₀ v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    cases hval : intDirDistLe src dst w N r₀ v with
    | top => exact absurd hval hne
    | coe d => exact ⟨d, rfl⟩
  choose P hP using hfin
  have hstable : ∀ v : V, intDirDistLe src dst w (N + 1) r₀ v = (P v : WithTop ℤ) := by
    intro v
    apply le_antisymm
    · rw [← hP v]; exact intDirDistLe_mono_le src dst w (Nat.le_succ N) r₀ v
    · cases hval : intDirDistLe src dst w (N + 1) r₀ v with
      | top => exact le_top
      | coe d =>
        obtain ⟨p, _, hpw⟩ := intDirDistLe_attained src dst w (N + 1) r₀ v d hval
        obtain ⟨q, hqnd, hqle⟩ := p.exists_simple_le_intWeight w hnoNeg
        have hlen : q.length ≤ N := by
          have := q.length_lt_card_of_nodup hqnd; omega
        have h1 := intDirDistLe_le_weight_aux src dst w q N hlen
        rw [hP v] at h1
        have h2 : P v ≤ q.intWeight w := WithTop.coe_le_coe.mp h1
        exact WithTop.coe_le_coe.mpr (by omega)
  have hPr0 : P r₀ = 0 := by
    apply le_antisymm
    · have h0 := intDirDistLe_le_weight_aux src dst w (.nil r₀) N (Nat.zero_le N)
      rw [hP r₀] at h0
      exact WithTop.coe_le_coe.mp h0
    · obtain ⟨p, _, hpw⟩ := intDirDistLe_attained src dst w N r₀ r₀ (P r₀) (hP r₀)
      by_contra hlt
      push Not at hlt
      exact hnoNeg ⟨r₀, p, by omega⟩
  refine ⟨P, hPr0, fun a => ?_⟩
  have hstep := intDirDistLe_step src dst w N r₀ a
  rw [hstable (dst a), hP (src a), ← WithTop.coe_add] at hstep
  have hle : P (dst a) ≤ P (src a) + w a := WithTop.coe_le_coe.mp hstep
  omega

/-! ### 4. Undirected Walks, Reversal, Walk Flows, and Potential Telescoping -/

/-- Reverse an undirected walk, flipping edge orientations and preserving undirected weights. -/
def undirWalkReverse {V E : Type} {src dst : E → V} {u v : V} :
    DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v →
    DirWalk (undirArcSrc src dst) (undirArcDst src dst) v u
  | .nil x => .nil x
  | .cons (e, b) hs hd rest =>
    (undirWalkReverse rest).append
      (.cons (e, !b) (by cases b <;> simpa [undirArcSrc, undirArcDst] using hd)
        (by cases b <;> simpa [undirArcSrc, undirArcDst] using hs) (.nil _))

lemma undirWalkReverse_weight {V E : Type} {src dst : E → V} (w : E → ℝ) {u v : V}
    (p : DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v) :
    (undirWalkReverse p).weight (fun a => w a.1) = p.weight (fun a => w a.1) := by
  induction p with
  | nil _ => rfl
  | cons a hs hd rest ih =>
    rcases a with ⟨e, b⟩
    simp only [undirWalkReverse, DirWalk.weight_append, DirWalk.weight, add_zero, ih]
    ring

lemma undirReachable_refl {V E : Type} (src dst : E → V) (S : Finset E) (u : V) :
    UndirReachable src dst S u u := ⟨.nil u⟩

lemma undirReachable_symm {V E : Type} {src dst : E → V} {S : Finset E} {u v : V}
    (h : UndirReachable src dst S u v) : UndirReachable src dst S v u :=
  h.elim fun p => ⟨undirWalkReverse p⟩

lemma undirReachable_trans {V E : Type} {src dst : E → V} {S : Finset E} {u v w : V}
    (h1 : UndirReachable src dst S u v) (h2 : UndirReachable src dst S v w) :
    UndirReachable src dst S u w :=
  h1.elim fun p => h2.elim fun q => ⟨p.append q⟩

lemma undirReachable_mono {V E : Type} {src dst : E → V} {S T : Finset E}
    (hsub : S ⊆ T) {u v : V} (h : UndirReachable src dst S u v) :
    UndirReachable src dst T u v :=
  h.elim fun p =>
    ⟨p.mapArcs (fun a => (⟨a.1.1, hsub a.1.2⟩, a.2))
      (fun a => by rcases a with ⟨e, b⟩; cases b <;> rfl)
      (fun a => by rcases a with ⟨e, b⟩; cases b <;> rfl)⟩

lemma undirReachable_edge {V E : Type} (src dst : E → V) {S : Finset E} {e : E} (he : e ∈ S) :
    UndirReachable src dst S (src e) (dst e) :=
  ⟨.cons (⟨e, he⟩, true) rfl rfl (.nil _)⟩

lemma undirWalk_weight_nonneg {V E : Type} {src dst : E → V} (w : E → ℝ)
    (hw : ∀ e : E, 0 ≤ w e) {u v : V}
    (p : DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v) :
    0 ≤ p.weight (fun a => w a.1) := by
  induction p with
  | nil _ => exact le_rfl
  | cons a _ _ rest ih =>
    simp only [DirWalk.weight]
    exact add_nonneg (hw a.1) ih

lemma undir_noNegCycle {V E : Type} (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S : Finset E) :
    ¬ HasNegDirCycle
      (undirArcSrc (fun e : S => src e.1) (fun e : S => dst e.1))
      (undirArcDst (fun e : S => src e.1) (fun e : S => dst e.1))
      (fun a => w a.1.1) := by
  rintro ⟨u, c, hlt⟩
  have hnn := undirWalk_weight_nonneg (fun e : S => w e.1) (fun e => hw e.1) c
  linarith

lemma undirDistOn_nonneg {V E : Type} [Fintype V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset E) {u v : V}
    (hreach : UndirReachable src dst S u v) :
    0 ≤ undirDistOn src dst w S u v := by
  have : Fintype S := Finset.fintypeCoeSort S
  unfold undirDistOn
  obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ (undir_noNegCycle src dst w hw S) hreach).1
  rw [← hqw]
  exact undirWalk_weight_nonneg (fun e : S => w e.1) (fun e => hw e.1) q

lemma undirDistOn_pos {V E : Type} [Fintype V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 < w e) (S : Finset E) {u v : V}
    (hreach : UndirReachable src dst S u v) (hne : u ≠ v) :
    0 < undirDistOn src dst w S u v := by
  have : Fintype S := Finset.fintypeCoeSort S
  unfold undirDistOn
  obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _
    (undir_noNegCycle src dst w (fun e => le_of_lt (hw e)) S) hreach).1
  rw [← hqw]
  cases q with
  | nil _ => exact absurd rfl hne
  | cons a _ _ rest =>
    simp only [DirWalk.weight]
    have h1 : 0 < w a.1.1 := hw a.1.1
    have h2 : 0 ≤ rest.weight (fun x => w x.1.1) :=
      undirWalk_weight_nonneg (fun e : S => w e.1) (fun e => le_of_lt (hw e.1)) rest
    linarith

lemma undirDistOn_symm {V E : Type} [Fintype V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset E) {u v : V}
    (hreach : UndirReachable src dst S u v) :
    undirDistOn src dst w S u v = undirDistOn src dst w S v u := by
  have : Fintype S := Finset.fintypeCoeSort S
  have hno := undir_noNegCycle src dst w hw S
  unfold undirDistOn
  apply le_antisymm
  · obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno (undirReachable_symm hreach)).1
    have h1 := dirDist_le_weight _ _ _ hno (undirWalkReverse q)
    rw [undirWalkReverse_weight (fun e : S => w e.1) q, hqw] at h1
    exact h1
  · obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno hreach).1
    have h1 := dirDist_le_weight _ _ _ hno (undirWalkReverse q)
    rw [undirWalkReverse_weight (fun e : S => w e.1) q, hqw] at h1
    exact h1

lemma undirDistOn_abs_sub_le {V E : Type} [Fintype V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset E)
    (hconn : UndirConnected src dst S) (u : V) {e : E} (he : e ∈ S) :
    |undirDistOn src dst w S u (dst e) - undirDistOn src dst w S u (src e)| ≤ w e := by
  have : Fintype S := Finset.fintypeCoeSort S
  have hno := undir_noNegCycle src dst w hw S
  unfold undirDistOn
  have h1 := dirDist_triangle _ _ _ hno (⟨e, he⟩, true) (hconn u (src e))
  have h2 := dirDist_triangle _ _ _ hno (⟨e, he⟩, false) (hconn u (dst e))
  simp only [undirArcSrc, undirArcDst] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private lemma sum_ite_add_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (f : E → V) (z : V) (e : E) (c : ℝ) (g : E → ℝ) :
    (∑ x : E, if f x = z then (if x = e then c else 0) + g x else 0) =
      (if f e = z then c else 0) + ∑ x : E, if f x = z then g x else 0 := by
  have hsplit : ∀ x : E,
      (if f x = z then (if x = e then c else 0) + g x else 0) =
      (if x = e then (if f e = z then c else 0) else 0) + (if f x = z then g x else 0) := by
    intro x
    by_cases hxe : x = e
    · subst hxe; split_ifs <;> ring
    · simp [hxe]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma undirWalkFlow_isUnitFlow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {src dst : E → V} {u v : V}
    (p : DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v) :
    IsUnitFlowOn src dst u v (undirWalkFlow p) := by
  induction p with
  | nil x =>
    intro w; simp [undirWalkFlow]
  | @cons u' v' w' a hs hd rest ih =>
    rcases a with ⟨e, b⟩
    intro z
    have ihz := ih z
    cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd <;> simp only [undirWalkFlow]
    · rw [sum_ite_add_single src z e (-1) (undirWalkFlow rest),
          sum_ite_add_single dst z e (-1) (undirWalkFlow rest), hs, hd]
      have he1 : (v' = z) ↔ (z = v') := eq_comm
      have he2 : (u' = z) ↔ (z = u') := eq_comm
      simp only [he1, he2]
      split_ifs at ihz ⊢ <;> linarith
    · rw [sum_ite_add_single src z e 1 (undirWalkFlow rest),
          sum_ite_add_single dst z e 1 (undirWalkFlow rest), hs, hd]
      have he1 : (u' = z) ↔ (z = u') := eq_comm
      have he2 : (v' = z) ↔ (z = v') := eq_comm
      simp only [he1, he2]
      split_ifs at ihz ⊢ <;> linarith

lemma undirWalkFlow_weightedL1_le {V E : Type} [Fintype E] [DecidableEq E]
    {src dst : E → V} (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {u v : V}
    (p : DirWalk (undirArcSrc src dst) (undirArcDst src dst) u v) :
    (∑ e : E, w e * |undirWalkFlow p e|) ≤ p.weight (fun a => w a.1) := by
  induction p with
  | nil _ => simp [undirWalkFlow, DirWalk.weight]
  | cons a hs hd rest ih =>
    rcases a with ⟨e, b⟩
    have hstep : ∀ x : E, w x * |undirWalkFlow (DirWalk.cons (e, b) hs hd rest) x| ≤
        (if x = e then w e else 0) + w x * |undirWalkFlow rest x| := by
      intro x
      cases b <;> simp only [undirWalkFlow]
      · by_cases hxe : x = e
        · subst hxe; simp only [↓reduceIte]
          have htri := abs_add_le (-1 : ℝ) (undirWalkFlow rest x)
          rw [abs_neg, abs_one] at htri
          nlinarith [hw x]
        · simp [hxe]
      · by_cases hxe : x = e
        · subst hxe; simp only [↓reduceIte]
          have htri := abs_add_le (1 : ℝ) (undirWalkFlow rest x)
          rw [abs_one] at htri
          nlinarith [hw x]
        · simp [hxe]
    calc (∑ x : E, w x * |undirWalkFlow (DirWalk.cons (e, b) hs hd rest) x|)
        ≤ ∑ x : E, ((if x = e then w e else 0) + w x * |undirWalkFlow rest x|) :=
          Finset.sum_le_sum fun x _ => hstep x
      _ = (∑ x : E, if x = e then w e else 0) + ∑ x : E, w x * |undirWalkFlow rest x| :=
          Finset.sum_add_distrib
      _ = w e + ∑ x : E, w x * |undirWalkFlow rest x| := by simp
      _ ≤ w e + rest.weight (fun a => w a.1) := by linarith
      _ = (DirWalk.cons (e, b) hs hd rest).weight (fun a => w a.1) := rfl

/-- Fundamental potential-telescoping identity: pairing any unit flow from `u` to `v` with
vertex potential differences `φ (dst e) - φ (src e)` equals `φ v - φ u`. -/
lemma unitFlow_potential_sum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (u v : V) (α : E → ℝ) (hflow : IsUnitFlowOn src dst u v α)
    (φ : V → ℝ) :
    (∑ e : E, α e * (φ (dst e) - φ (src e))) = φ v - φ u := by
  have h1 : (∑ e : E, α e * (φ (dst e) - φ (src e))) =
      (∑ e : E, α e * φ (dst e)) - (∑ e : E, α e * φ (src e)) := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext e; ring
  have hdst : (∑ e : E, α e * φ (dst e)) =
      ∑ z : V, φ z * (∑ e : E, if dst e = z then α e else 0) := by
    calc (∑ e : E, α e * φ (dst e))
        = ∑ e : E, ∑ z : V, if dst e = z then φ z * α e else 0 := by
          congr 1; ext e; rw [Finset.sum_ite_eq]; simp [mul_comm]
      _ = ∑ z : V, ∑ e : E, if dst e = z then φ z * α e else 0 := Finset.sum_comm
      _ = ∑ z : V, φ z * (∑ e : E, if dst e = z then α e else 0) := by
          congr 1; ext z; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
  have hsrc : (∑ e : E, α e * φ (src e)) =
      ∑ z : V, φ z * (∑ e : E, if src e = z then α e else 0) := by
    calc (∑ e : E, α e * φ (src e))
        = ∑ e : E, ∑ z : V, if src e = z then φ z * α e else 0 := by
          congr 1; ext e; rw [Finset.sum_ite_eq]; simp [mul_comm]
      _ = ∑ z : V, ∑ e : E, if src e = z then φ z * α e else 0 := Finset.sum_comm
      _ = ∑ z : V, φ z * (∑ e : E, if src e = z then α e else 0) := by
          congr 1; ext z; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
  rw [h1, hdst, hsrc, ← Finset.sum_sub_distrib]
  have hstep : ∀ z : V,
      φ z * (∑ e : E, if dst e = z then α e else 0) -
        φ z * (∑ e : E, if src e = z then α e else 0) =
      (if z = v then φ v else 0) - (if z = u then φ u else 0) := by
    intro z
    have hz := hflow z
    have hmul : φ z * ((∑ e : E, if dst e = z then α e else 0) -
        (∑ e : E, if src e = z then α e else 0)) =
      φ z * ((if z = v then (1 : ℝ) else 0) - (if z = u then 1 else 0)) := by
      congr 1; linarith
    calc φ z * (∑ e : E, if dst e = z then α e else 0) -
          φ z * (∑ e : E, if src e = z then α e else 0)
        = φ z * ((∑ e : E, if dst e = z then α e else 0) -
            (∑ e : E, if src e = z then α e else 0)) := by ring
      _ = φ z * ((if z = v then (1 : ℝ) else 0) - (if z = u then 1 else 0)) := hmul
      _ = (if z = v then φ v else 0) - (if z = u then φ u else 0) := by
          split_ifs with hzv hzu <;> subst_vars <;> ring
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib]
  simp

/-- Dual lower bound: in a connected multigraph with weights `w ≥ 0`, zeros allowed, every unit flow
from `u` to `v` has weighted cost `∑_e w_e |α_e|` at least the shortest distance. -/
lemma undirDistOn_le_unitFlow_weightedL1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hconn : UndirConnected src dst Finset.univ) (u v : V) (α : E → ℝ)
    (hflow : IsUnitFlowOn src dst u v α) :
    undirDistOn src dst w Finset.univ u v ≤ ∑ e : E, w e * |α e| := by
  let φ : V → ℝ := fun z => undirDistOn src dst w Finset.univ u z
  have htel := unitFlow_potential_sum src dst u v α hflow φ
  have hφu : φ u = 0 := dirDist_self _ _ _ (undir_noNegCycle src dst w hw Finset.univ) u
  have hφv : φ v - φ u = undirDistOn src dst w Finset.univ u v := by simp [φ, hφu]
  rw [← hφv, ← htel]
  apply Finset.sum_le_sum
  intro e _
  have habs := undirDistOn_abs_sub_le src dst w hw Finset.univ hconn u (Finset.mem_univ e)
  calc α e * (φ (dst e) - φ (src e))
      ≤ |α e * (φ (dst e) - φ (src e))| := le_abs_self _
    _ = |α e| * |φ (dst e) - φ (src e)| := abs_mul _ _
    _ ≤ |α e| * w e := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = w e * |α e| := mul_comm _ _

end IntervalFlowRoundingGap
