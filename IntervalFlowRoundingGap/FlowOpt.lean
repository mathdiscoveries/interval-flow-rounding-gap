/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.Trees
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Flow-Estimator Duality, Chebyshev Minimax, and Universal Conserved Lower Bounds
(`IntervalFlowRoundingGap.FlowOpt`)

Proves Compared Theorems 1, 2, and 3:
- `unbiased_flow_correspondence_and_unconstrained_minimax` (Theorem 1).
- `chebyshev_radius_and_nonlinear_minimax` (Theorem 2).
- `universal_lower_bounds_and_conserved_optima_existence` (Theorem 3), plus reusable non-negative
  quotient-flow lower bounds (`contracted_unitFlow_of_unbiased`, `contracted_lower_bound_nonneg`)
  used directly by Theorem 4 (`ContractedMst.lean`).
-/

@[expose] public section

namespace IntervalFlowRoundingGap

open scoped ENNReal

/-! ### 1. Real Cumulative Potential & Unbiased Flow Correspondence (Theorem 1) -/

lemma cumPotential_zero {n : ℕ} (q : Fin n → ℝ) : cumPotential q 0 = 0 := by
  simp [cumPotential]

lemma cumPotential_succ {n : ℕ} (q : Fin n → ℝ) (r : Fin n) :
    cumPotential q r.succ - cumPotential q r.castSucc = q r := by
  unfold cumPotential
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

lemma cumPotential_of_diffs {n : ℕ} (P : Fin (n + 1) → ℝ) (hP0 : P 0 = 0) :
    ∀ v : Fin (n + 1), cumPotential (fun r : Fin n => P r.succ - P r.castSucc) v = P v := by
  intro v
  rcases v with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, cumPotential_zero, hP0]
  | succ k ih =>
    have hk : k < n := by omega
    let r : Fin n := ⟨k, hk⟩
    have hstep := cumPotential_succ (fun r : Fin n => P r.succ - P r.castSucc) r
    have hcast : r.castSucc = ⟨k, by omega⟩ := rfl
    have hsucc : r.succ = ⟨k + 1, hm⟩ := rfl
    rw [hcast, hsucc] at hstep
    have hprev := ih (by omega)
    linarith

lemma isUnbiased_iff_isUnitFlow {n : ℕ} (G : SpanGraph n) (r : Fin n) (α : G.Edge → ℝ) :
    IsUnbiased G r α ↔ IsUnitFlow G r.castSucc r.succ α := by
  constructor
  · intro hunb
    -- First prove vertex divergence for every `w ≠ 0` by evaluating at potential `P = 1_{· = w}`
    have hnz : ∀ w : Fin (n + 1), w ≠ 0 →
        (∑ e : G.Edge, if e.1.1 = w then α e else 0) -
        (∑ e : G.Edge, if e.1.2 = w then α e else 0) =
        (if w = r.castSucc then (1 : ℝ) else 0) - (if w = r.succ then 1 else 0) := by
      intro w hw0
      let P : Fin (n + 1) → ℝ := fun z => if z = w then 1 else 0
      have hP0 : P 0 = 0 := by simp [P, hw0.symm]
      let q : Fin n → ℝ := fun k => P k.succ - P k.castSucc
      have hcum : ∀ v, cumPotential q v = P v := cumPotential_of_diffs P hP0
      have hspec := hunb q
      have hlhs : linEst α (fun e => spanVal q e.1) =
          (∑ e : G.Edge, if e.1.2 = w then α e else 0) -
          (∑ e : G.Edge, if e.1.1 = w then α e else 0) := by
        unfold linEst spanVal
        simp_rw [hcum, P]
        rw [← Finset.sum_sub_distrib]
        congr 1; ext e; split_ifs <;> ring
      rw [hlhs] at hspec
      have hrhs : q r = (if w = r.succ then (1 : ℝ) else 0) - (if w = r.castSucc then 1 else 0) := by
        simp [q, P, eq_comm]
      rw [hrhs] at hspec
      linarith
    intro w
    by_cases hw0 : w = 0
    · subst hw0
      -- Total divergence over all vertices is 0, and RHS also sums to 0
      have hsum_lhs : (∑ z : Fin (n + 1),
          ((∑ e : G.Edge, if e.1.1 = z then α e else 0) -
           (∑ e : G.Edge, if e.1.2 = z then α e else 0))) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hs1 : (∑ z : Fin (n + 1), ∑ e : G.Edge, if e.1.1 = z then α e else 0) =
            ∑ e : G.Edge, α e := by
          rw [Finset.sum_comm]; congr 1; ext e; rw [Finset.sum_ite_eq]; simp
        have hs2 : (∑ z : Fin (n + 1), ∑ e : G.Edge, if e.1.2 = z then α e else 0) =
            ∑ e : G.Edge, α e := by
          rw [Finset.sum_comm]; congr 1; ext e; rw [Finset.sum_ite_eq]; simp
        rw [hs1, hs2, sub_self]
      have hsum_rhs : (∑ z : Fin (n + 1),
          ((if z = r.castSucc then (1 : ℝ) else 0) - (if z = r.succ then 1 else 0))) = 0 := by
        rw [Finset.sum_sub_distrib]; simp
      have hsplit_lhs := Finset.add_sum_erase Finset.univ
        (fun z : Fin (n + 1) =>
          (∑ e : G.Edge, if e.1.1 = z then α e else 0) -
          (∑ e : G.Edge, if e.1.2 = z then α e else 0)) (Finset.mem_univ (0 : Fin (n + 1)))
      have hsplit_rhs := Finset.add_sum_erase Finset.univ
        (fun z : Fin (n + 1) =>
          (if z = r.castSucc then (1 : ℝ) else 0) - (if z = r.succ then 1 else 0))
        (Finset.mem_univ (0 : Fin (n + 1)))
      have hrest : (∑ z ∈ Finset.univ.erase (0 : Fin (n + 1)),
          ((∑ e : G.Edge, if e.1.1 = z then α e else 0) -
           (∑ e : G.Edge, if e.1.2 = z then α e else 0))) =
          ∑ z ∈ Finset.univ.erase (0 : Fin (n + 1)),
          ((if z = r.castSucc then (1 : ℝ) else 0) - (if z = r.succ then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact hnz z (Finset.ne_of_mem_erase hz)
      linarith
    · exact hnz w hw0
  · intro hflow q
    unfold linEst spanVal
    rw [unitFlow_potential_sum (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
      r.castSucc r.succ α hflow (cumPotential q)]
    exact cumPotential_succ q r

lemma isConservedLin_iff {n : ℕ} (G : SpanGraph n) (α : Fin n → G.Edge → ℝ) :
    IsConservedLin G α ↔
      ∀ e : G.Edge, (∑ s : Fin n, α s e) = if e = G.eFY then 1 else 0 := by
  constructor
  · intro hcons e
    let y : G.Edge → ℝ := fun x => if x = e then 1 else 0
    have hy := hcons y
    have hlhs : (∑ s : Fin n, linEst (α s) y) = ∑ s : Fin n, α s e := by
      congr 1; ext s
      unfold linEst
      rw [Finset.sum_eq_single e]
      · simp [y]
      · intro x _ hne; simp [y, hne]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hlhs] at hy
    simpa [y, eq_comm] using hy
  · intro hsum y
    calc (∑ s : Fin n, linEst (α s) y)
        = ∑ s : Fin n, ∑ e : G.Edge, α s e * y e := rfl
      _ = ∑ e : G.Edge, ∑ s : Fin n, α s e * y e := Finset.sum_comm
      _ = ∑ e : G.Edge, (∑ s : Fin n, α s e) * y e := by
          congr 1; ext e; rw [Finset.sum_mul]
      _ = ∑ e : G.Edge, (if e = G.eFY then (1 : ℝ) else 0) * y e := by
          congr 1; ext e; rw [hsum e]
      _ = y G.eFY := by
          rw [Finset.sum_eq_single G.eFY]
          · simp
          · intro e _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ G.eFY) h

lemma weightedL1_nonneg {n : ℕ} {G : SpanGraph n} (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e)
    (α : G.Edge → ℝ) : 0 ≤ weightedL1 ε α :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hε e) (abs_nonneg _)

lemma worstCaseErr_linEst {n : ℕ} (G : SpanGraph n) (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e)
    (r : Fin n) (α : G.Edge → ℝ) (hunb : IsUnbiased G r α) :
    worstCaseErr G ε r (linEst α) = ENNReal.ofReal (weightedL1 ε α) := by
  unfold worstCaseErr
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun _ => iSup_le fun q => iSup_le fun hq => ?_
    apply ENNReal.ofReal_le_ofReal
    have hdiff : linEst α y - q r = ∑ e : G.Edge, α e * (y e - spanVal q e.1) := by
      have hqeq := hunb q
      rw [← hqeq]
      unfold linEst
      rw [← Finset.sum_sub_distrib]
      congr 1; ext e; ring
    rw [hdiff]
    calc |∑ e : G.Edge, α e * (y e - spanVal q e.1)|
        ≤ ∑ e : G.Edge, |α e * (y e - spanVal q e.1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e : G.Edge, |α e| * |spanVal q e.1 - y e| := by
          congr 1; ext e; rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ e : G.Edge, |α e| * ε e := by
          apply Finset.sum_le_sum; intro e _
          exact mul_le_mul_of_nonneg_left (hq e) (abs_nonneg _)
      _ = weightedL1 ε α := by
          unfold weightedL1; congr 1; ext e; ring
  · let y0 : G.Edge → ℝ := fun e => if 0 ≤ α e then ε e else -ε e
    have hy0_feas : (0 : Fin n → ℝ) ∈ FeasibleFlowPolytope G ε y0 := by
      intro e
      have hs0 : spanVal (0 : Fin n → ℝ) e.1 = 0 := by simp [spanVal, cumPotential]
      rw [hs0, zero_sub, abs_neg]
      dsimp [y0]
      split_ifs
      · rw [abs_of_nonneg (hε e)]
      · rw [abs_neg, abs_of_nonneg (hε e)]
    have hy0_cons : y0 ∈ ConsistentObs G ε := ⟨0, hy0_feas⟩
    refine le_trans ?_ (le_iSup₂_of_le y0 hy0_cons (le_iSup₂_of_le (0 : Fin n → ℝ) hy0_feas le_rfl))
    have hval : |linEst α y0 - (0 : Fin n → ℝ) r| = weightedL1 ε α := by
      simp only [Pi.zero_apply, sub_zero]
      have hlin : linEst α y0 = weightedL1 ε α := by
        unfold linEst weightedL1
        congr 1; ext e
        dsimp [y0]
        split_ifs with hnonneg
        · rw [abs_of_nonneg hnonneg]; ring
        · push Not at hnonneg; rw [abs_of_neg hnonneg]; ring
      rw [hlin, abs_of_nonneg (weightedL1_nonneg ε hε α)]
    rw [hval]

private def liftUnivWalk {n : ℕ} {G : SpanGraph n} {u v : Fin (n + 1)}
    (q : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v) :
    DirWalk
      (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
      (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) u v :=
  q.mapArcs (fun a => (a.1.1, a.2))
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)

private def undirToBidirWalk {n : ℕ} {G : SpanGraph n} {u v : Fin (n + 1)}
    (q : DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v) :
    DirWalk (bidirSrc G) (bidirDst G) u v :=
  q.mapArcs (fun a => if a.2 then Sum.inl a.1.1 else Sum.inr a.1.1)
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)

private def bidirToUndirWalk {n : ℕ} {G : SpanGraph n} {u v : Fin (n + 1)}
    (q : DirWalk (bidirSrc G) (bidirDst G) u v) :
    DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v :=
  q.mapArcs (fun a => match a with
      | Sum.inl e => (⟨e, Finset.mem_univ e⟩, true)
      | Sum.inr e => (⟨e, Finset.mem_univ e⟩, false))
    (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl)

lemma exists_unbiased_shortest_path {n : ℕ} (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e) (r : Fin n) :
    (∃ α : G.Edge → ℝ, IsUnbiased G r α ∧ weightedL1 ε α = undirDist G ε r.castSucc r.succ) ∧
    (∀ α : G.Edge → ℝ, IsUnbiased G r α → undirDist G ε r.castSucc r.succ ≤ weightedL1 ε α) := by
  have hlower : ∀ α : G.Edge → ℝ, IsUnbiased G r α →
      undirDist G ε r.castSucc r.succ ≤ weightedL1 ε α := by
    intro α hunb
    exact undirDistOn_le_unitFlow_weightedL1 (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
      ε hε hconn r.castSucc r.succ α ((isUnbiased_iff_isUnitFlow G r α).mp hunb)
  refine ⟨?_, hlower⟩
  have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
  have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hε Finset.univ
  obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno (hconn r.castSucc r.succ)).1
  let qlift := liftUnivWalk q
  let α : G.Edge → ℝ := undirWalkFlow qlift
  have hunb : IsUnbiased G r α :=
    (isUnbiased_iff_isUnitFlow G r α).mpr (undirWalkFlow_isUnitFlow qlift)
  have hle : weightedL1 ε α ≤ undirDist G ε r.castSucc r.succ := by
    have h1 := undirWalkFlow_weightedL1_le ε hε qlift
    have h2 : qlift.weight (fun a => ε a.1) = q.weight (fun a => ε a.1.1) := by
      dsimp only [qlift, liftUnivWalk]
      rw [DirWalk.weight_mapArcs]
      rfl
    rw [h2, hqw] at h1
    exact h1
  exact ⟨α, hunb, le_antisymm hle (hlower α hunb)⟩

lemma optFree_eq_sup_undirDist {n : ℕ} (hn : 1 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e) :
    optFree G ε (by omega) =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun s : Fin n => undirDist G ε s.castSucc s.succ) := by
  unfold optFree
  congr 1; ext s
  obtain ⟨⟨αs, hunbs, heqs⟩, hlows⟩ := exists_unbiased_shortest_path G hconn ε hε s
  apply le_antisymm
  · exact csInf_le ⟨undirDist G ε s.castSucc s.succ, fun c ⟨α, hu, hc⟩ => hc ▸ hlows α hu⟩
      ⟨αs, hunbs, heqs⟩
  · exact le_csInf ⟨weightedL1 ε αs, αs, hunbs, rfl⟩ (fun c ⟨α, hu, hc⟩ => hc ▸ hlows α hu)

/-- Theorem 1 (Foundational: Unbiased Flow-Estimator Correspondence & Unconstrained Minimax
Optimality). -/
theorem unbiased_flow_correspondence_and_unconstrained_minimax
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 < ε e) (r : Fin n) :
    (∀ α : G.Edge → ℝ, IsUnbiased G r α ↔ IsUnitFlow G r.castSucc r.succ α) ∧
    (∀ α : G.Edge → ℝ, IsUnbiased G r α →
      worstCaseErr G ε r (linEst α) = ENNReal.ofReal (weightedL1 ε α)) ∧
    (∀ α : Fin n → G.Edge → ℝ,
      IsConservedLin G α ↔
        ∀ e : G.Edge, (∑ s : Fin n, α s e) = if e = G.eFY then 1 else 0) ∧
    ((∃ α : G.Edge → ℝ, IsUnbiased G r α ∧ weightedL1 ε α = undirDist G ε r.castSucc r.succ) ∧
      (∀ α : G.Edge → ℝ, IsUnbiased G r α → undirDist G ε r.castSucc r.succ ≤ weightedL1 ε α) ∧
      (optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
        Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
          (fun s : Fin n => undirDist G ε s.castSucc s.succ)) ∧
      (∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ) ∧
      (∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        IsUnbiased G r (undirWalkFlow p) ∧
          weightedL1 ε (undirWalkFlow p) = undirDist G ε r.castSucc r.succ)) := by
  have hεnn : ∀ e, 0 ≤ ε e := fun e => le_of_lt (hε e)
  obtain ⟨hex, hlow⟩ := exists_unbiased_shortest_path G hconn ε hεnn r
  have hex_walk :
      ∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ := by
    have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
    have hno := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn Finset.univ
    obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno (hconn r.castSucc r.succ)).1
    refine ⟨liftUnivWalk q, ?_⟩
    dsimp only [liftUnivWalk]
    rw [DirWalk.weight_mapArcs]
    exact hqw
  have hall_walk :
      ∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        IsUnbiased G r (undirWalkFlow p) ∧
          weightedL1 ε (undirWalkFlow p) = undirDist G ε r.castSucc r.succ := by
    intro p hp
    have hunb : IsUnbiased G r (undirWalkFlow p) :=
      (isUnbiased_iff_isUnitFlow G r _).mpr (undirWalkFlow_isUnitFlow p)
    have hle : weightedL1 ε (undirWalkFlow p) ≤ undirDist G ε r.castSucc r.succ :=
      (undirWalkFlow_weightedL1_le ε hεnn p).trans (le_of_eq hp)
    exact ⟨hunb, le_antisymm hle (hlow _ hunb)⟩
  exact ⟨isUnbiased_iff_isUnitFlow G r,
    fun α hu => worstCaseErr_linEst G ε hεnn r α hu,
    isConservedLin_iff G,
    hex, hlow, optFree_eq_sup_undirDist (by omega) G hconn ε hεnn, hex_walk, hall_walk⟩

/-! ### 2. Chebyshev Radius & Nonlinear Unconstrained Minimax (Theorem 2) -/

private lemma potential_le_realWeight {V A : Type} {src dst : A → V} (w : A → ℝ)
    (P : V → ℝ) (hP : ∀ a : A, P (dst a) - P (src a) ≤ w a) {u v : V}
    (p : DirWalk src dst u v) : P v - P u ≤ p.weight w := by
  induction p with
  | nil _ => simp [DirWalk.weight]
  | cons a hs hd rest ih =>
    have ha := hP a
    rw [hs, hd] at ha
    simp only [DirWalk.weight]
    linarith

private lemma bidir_reachable {n : ℕ} (G : SpanGraph n) (hconn : G.IsConnected)
    (u v : Fin (n + 1)) : Nonempty (DirWalk (bidirSrc G) (bidirDst G) u v) := by
  obtain ⟨p⟩ := hconn u v
  refine ⟨p.mapArcs (fun a => if a.2 then Sum.inl a.1.1 else Sum.inr a.1.1) ?_ ?_⟩
  · intro a; rcases a with ⟨e, b⟩; cases b <;> rfl
  · intro a; rcases a with ⟨e, b⟩; cases b <;> rfl

/-- Theorem 2 (Foundational: Data-Adaptive Chebyshev Radius & Nonlinear Unconstrained Minimax
Equivalence). -/
theorem chebyshev_radius_and_nonlinear_minimax
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 < ε e) :
    (∀ y : G.Edge → ℝ,
      y ∈ ConsistentObs G ε ↔ ¬ HasNegDirCycle (bidirSrc G) (bidirDst G) (bidirWeight ε y)) ∧
    (∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
      {x : ℝ | ∃ q ∈ FeasibleFlowPolytope G ε y, q r = x} =
        Set.Icc
          (-dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc)
          (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ) ∧
      (⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |chebEst G ε y r - q r|) = ENNReal.ofReal (chebRadius G ε y r) ∧
      (⨅ c : ℝ, ⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |c - q r|) = ENNReal.ofReal (chebRadius G ε y r)) ∧
    ((∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
        chebRadius G ε y r ≤ undirDist G ε r.castSucc r.succ) ∧
      (0 : G.Edge → ℝ) ∈ ConsistentObs G ε ∧
      ∀ r : Fin n, chebRadius G ε 0 r = undirDist G ε r.castSucc r.succ) ∧
    (∀ r : Fin n,
      (⨅ qHat : (G.Edge → ℝ) → ℝ, worstCaseErr G ε r qHat) =
        ENNReal.ofReal (undirDist G ε r.castSucc r.succ) ∧
      (∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ) ∧
      (∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        worstCaseErr G ε r (linEst (undirWalkFlow p)) =
          ENNReal.ofReal (undirDist G ε r.castSucc r.succ))) := by
  have hεnn : ∀ e, 0 ≤ ε e := fun e => le_of_lt (hε e)
  -- Part 1: consistency iff no negative cycle
  have hpart1 : ∀ y : G.Edge → ℝ,
      y ∈ ConsistentObs G ε ↔ ¬ HasNegDirCycle (bidirSrc G) (bidirDst G) (bidirWeight ε y) := by
    intro y
    constructor
    · rintro ⟨q, hq⟩ ⟨u, c, hlt⟩
      have hP : ∀ a : G.Edge ⊕ G.Edge,
          cumPotential q (bidirDst G a) - cumPotential q (bidirSrc G a) ≤ bidirWeight ε y a := by
        intro a
        cases a with
        | inl e =>
          have h := abs_le.mp (hq e)
          simp only [bidirDst, bidirSrc, bidirWeight, spanVal] at h ⊢
          linarith
        | inr e =>
          have h := abs_le.mp (hq e)
          simp only [bidirDst, bidirSrc, bidirWeight, spanVal] at h ⊢
          linarith
      have htel := potential_le_realWeight (bidirWeight ε y) (cumPotential q) hP c
      linarith
    · intro hnoNeg
      let P : Fin (n + 1) → ℝ := fun v => dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) 0 v
      have hP0 : P 0 = 0 := dirDist_self _ _ _ hnoNeg 0
      refine ⟨fun k => P k.succ - P k.castSucc, fun e => ?_⟩
      have hspan : spanVal (fun k => P k.succ - P k.castSucc) e.1 = P e.1.2 - P e.1.1 := by
        unfold spanVal
        rw [cumPotential_of_diffs P hP0 e.1.2, cumPotential_of_diffs P hP0 e.1.1]
      rw [hspan, abs_le]
      have h1 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inl e) (bidir_reachable G hconn 0 e.1.1)
      have h2 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inr e) (bidir_reachable G hconn 0 e.1.2)
      simp only [bidirSrc, bidirDst, bidirWeight] at h1 h2
      constructor <;> linarith
  -- Part 2: projection interval & Chebyshev optimality
  have hpart2 : ∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
      {x : ℝ | ∃ q ∈ FeasibleFlowPolytope G ε y, q r = x} =
        Set.Icc
          (-dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc)
          (dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ) ∧
      (⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |chebEst G ε y r - q r|) = ENNReal.ofReal (chebRadius G ε y r) ∧
      (⨅ c : ℝ, ⨆ (q : Fin n → ℝ) (hq : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |c - q r|) = ENNReal.ofReal (chebRadius G ε y r) := by
    intro y hy r
    have hnoNeg := (hpart1 y).mp hy
    set u_hi := dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc r.succ
    set u_lo := -dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ r.castSucc
    -- Construct upper-endpoint witness `q⁺` and lower-endpoint witness `q⁻`
    let Pplus : Fin (n + 1) → ℝ := fun v =>
      dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc v -
      dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.castSucc 0
    have hPplus0 : Pplus 0 = 0 := sub_self _
    let qplus : Fin n → ℝ := fun k => Pplus k.succ - Pplus k.castSucc
    have hqplus_mem : qplus ∈ FeasibleFlowPolytope G ε y := by
      intro e
      have hsp : spanVal qplus e.1 = Pplus e.1.2 - Pplus e.1.1 := by
        unfold spanVal; rw [cumPotential_of_diffs Pplus hPplus0, cumPotential_of_diffs Pplus hPplus0]
      rw [hsp, abs_le]
      have h1 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inl e) (bidir_reachable G hconn r.castSucc e.1.1)
      have h2 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inr e) (bidir_reachable G hconn r.castSucc e.1.2)
      simp only [bidirSrc, bidirDst, bidirWeight] at h1 h2
      dsimp [Pplus]; constructor <;> linarith
    have hqplus_r : qplus r = u_hi := by
      dsimp [qplus, Pplus, u_hi]
      rw [dirDist_self (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg r.castSucc]
      ring
    let Pminus : Fin (n + 1) → ℝ := fun v =>
      dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ v -
      dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε y) r.succ 0
    have hPminus0 : Pminus 0 = 0 := sub_self _
    let qminus : Fin n → ℝ := fun k => Pminus k.succ - Pminus k.castSucc
    have hqminus_mem : qminus ∈ FeasibleFlowPolytope G ε y := by
      intro e
      have hsp : spanVal qminus e.1 = Pminus e.1.2 - Pminus e.1.1 := by
        unfold spanVal
        rw [cumPotential_of_diffs Pminus hPminus0, cumPotential_of_diffs Pminus hPminus0]
      rw [hsp, abs_le]
      have h1 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inl e) (bidir_reachable G hconn r.succ e.1.1)
      have h2 := dirDist_triangle (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (Sum.inr e) (bidir_reachable G hconn r.succ e.1.2)
      simp only [bidirSrc, bidirDst, bidirWeight] at h1 h2
      dsimp [Pminus]; constructor <;> linarith
    have hqminus_r : qminus r = u_lo := by
      dsimp [qminus, Pminus, u_lo]
      rw [dirDist_self (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg r.succ]
      ring
    -- Every `q ∈ P(y, ε)` obeys `u_lo ≤ q r ≤ u_hi`
    have hbounds : ∀ q ∈ FeasibleFlowPolytope G ε y, u_lo ≤ q r ∧ q r ≤ u_hi := by
      intro q hq
      have hP : ∀ a : G.Edge ⊕ G.Edge,
          cumPotential q (bidirDst G a) - cumPotential q (bidirSrc G a) ≤ bidirWeight ε y a := by
        intro a; cases a with
        | inl e => have h := abs_le.mp (hq e); simp only [bidirDst, bidirSrc, bidirWeight, spanVal] at h ⊢; linarith
        | inr e => have h := abs_le.mp (hq e); simp only [bidirDst, bidirSrc, bidirWeight, spanVal] at h ⊢; linarith
      obtain ⟨p1, _, hp1⟩ := (dirDist_attained (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (bidir_reachable G hconn r.castSucc r.succ)).1
      obtain ⟨p2, _, hp2⟩ := (dirDist_attained (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg
        (bidir_reachable G hconn r.succ r.castSucc)).1
      have ht1 := potential_le_realWeight (bidirWeight ε y) (cumPotential q) hP p1
      have ht2 := potential_le_realWeight (bidirWeight ε y) (cumPotential q) hP p2
      have hqr := cumPotential_succ q r
      constructor <;> linarith
    have hproj : {x : ℝ | ∃ q ∈ FeasibleFlowPolytope G ε y, q r = x} = Set.Icc u_lo u_hi := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact hbounds q hq
      · rintro ⟨hlo, hhi⟩
        by_cases heq : u_lo = u_hi
        · refine ⟨qplus, hqplus_mem, ?_⟩; linarith [hqplus_r]
        · have hlt : u_lo < u_hi := lt_of_le_of_ne (hlo.trans hhi) heq
          let t : ℝ := (x - u_lo) / (u_hi - u_lo)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          let qt : Fin n → ℝ := fun k => (1 - t) * qminus k + t * qplus k
          have hspan_lin : ∀ e : Fin (n + 1) × Fin (n + 1),
              spanVal qt e = (1 - t) * spanVal qminus e + t * spanVal qplus e := by
            intro e
            have hcp : ∀ v, cumPotential qt v = (1 - t) * cumPotential qminus v + t * cumPotential qplus v := by
              intro v
              unfold cumPotential
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              congr 1; ext k; split_ifs <;> simp [qt] <;> ring
            unfold spanVal; rw [hcp, hcp]; ring
          refine ⟨qt, fun e => ?_, ?_⟩
          · rw [hspan_lin e.1]
            have h1 := abs_le.mp (hqminus_mem e)
            have h2 := abs_le.mp (hqplus_mem e)
            rw [abs_le]
            constructor <;> nlinarith
          · dsimp [qt]; rw [hqminus_r, hqplus_r]
            dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hR_eq : chebRadius G ε y r = (u_hi - u_lo) / 2 := by
      unfold chebRadius; dsimp [u_hi, u_lo]; ring
    have hC_eq : chebEst G ε y r = (u_hi + u_lo) / 2 := by
      unfold chebEst; dsimp [u_hi, u_lo]; ring
    have hlo_le_hi : u_lo ≤ u_hi := by
      have := hbounds qplus hqplus_mem; linarith [hqplus_r]
    have hcheb_eq : (⨆ (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |chebEst G ε y r - q r|) = ENNReal.ofReal (chebRadius G ε y r) := by
      apply le_antisymm
      · refine iSup_le fun q => iSup_le fun hq => ENNReal.ofReal_le_ofReal ?_
        have hb := hbounds q hq
        rw [hC_eq, hR_eq, abs_le]
        constructor <;> linarith
      · refine le_trans ?_ (le_iSup₂_of_le qplus hqplus_mem le_rfl)
        apply ENNReal.ofReal_le_ofReal
        rw [hqplus_r, hC_eq, hR_eq]
        have hdiff : (u_hi + u_lo) / 2 - u_hi = -((u_hi - u_lo) / 2) := by ring
        rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    have hiInf_eq : (⨅ c : ℝ, ⨆ (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y),
        ENNReal.ofReal |c - q r|) = ENNReal.ofReal (chebRadius G ε y r) := by
      apply le_antisymm
      · exact (iInf_le _ (chebEst G ε y r)).trans hcheb_eq.le
      · refine le_iInf fun c => ?_
        have hle1 : ENNReal.ofReal |c - u_hi| ≤
            ⨆ (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y), ENNReal.ofReal |c - q r| := by
          rw [← hqplus_r]; exact le_iSup₂_of_le qplus hqplus_mem le_rfl
        have hle2 : ENNReal.ofReal |c - u_lo| ≤
            ⨆ (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε y), ENNReal.ofReal |c - q r| := by
          rw [← hqminus_r]; exact le_iSup₂_of_le qminus hqminus_mem le_rfl
        by_cases hcase : chebRadius G ε y r ≤ |c - u_hi|
        · exact (ENNReal.ofReal_le_ofReal hcase).trans hle1
        · have hcase2 : chebRadius G ε y r ≤ |c - u_lo| := by
            rw [hR_eq] at hcase ⊢
            have htri : u_hi - u_lo ≤ |c - u_hi| + |c - u_lo| := by
              have h1 : u_hi - c ≤ |c - u_hi| := by rw [abs_sub_comm]; exact le_abs_self _
              have h2 : c - u_lo ≤ |c - u_lo| := le_abs_self _
              linarith
            linarith
          exact (ENNReal.ofReal_le_ofReal hcase2).trans hle2
    exact ⟨hproj, hcheb_eq, hiInf_eq⟩
  -- Part 3: `chebRadius ≤ undirDist`, `0 ∈ ConsistentObs`, equality at `0`
  have h0_cons : (0 : G.Edge → ℝ) ∈ ConsistentObs G ε :=
    ⟨0, fun e => by simp [spanVal, cumPotential, hεnn e]⟩
  have hpart3_le : ∀ y : G.Edge → ℝ, y ∈ ConsistentObs G ε → ∀ r : Fin n,
      chebRadius G ε y r ≤ undirDist G ε r.castSucc r.succ := by
    intro y hy r
    have hnoNeg := (hpart1 y).mp hy
    have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
    have hnoU := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn Finset.univ
    obtain ⟨p, _, hpw⟩ := (dirDist_attained _ _ _ hnoU (hconn r.castSucc r.succ)).1
    let pfwd := undirToBidirWalk p
    let pbwd := undirToBidirWalk (undirWalkReverse p)
    -- Show `pfwd.weight + pbwd.weight = 2 * p.weight` by induction on `p`
    have hcancel : ∀ {u v : Fin (n + 1)}
        (w : DirWalk
          (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
            (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
            (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2)) u v),
        (undirToBidirWalk w).weight (bidirWeight ε y) +
        (undirToBidirWalk (undirWalkReverse w)).weight (bidirWeight ε y) =
        2 * w.weight (fun a => ε a.1.1) := by
      intro u v w
      induction w with
      | nil _ => simp [undirToBidirWalk, undirWalkReverse, DirWalk.mapArcs, DirWalk.weight]
      | cons a hs hd rest ih =>
        rcases a with ⟨e, b⟩
        have happ : ∀ {x y' z : Fin (n + 1)}
            (w1 : DirWalk
              (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
                (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2))
              (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
                (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2)) x y')
            (w2 : DirWalk
              (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
                (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2))
              (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1)
                (fun e : (Finset.univ : Finset G.Edge) => e.1.1.2)) y' z),
            (undirToBidirWalk (w1.append w2)).weight (bidirWeight ε y) =
            (undirToBidirWalk w1).weight (bidirWeight ε y) +
            (undirToBidirWalk w2).weight (bidirWeight ε y) := by
          intro x y' z w1 w2
          simp only [undirToBidirWalk, DirWalk.weight_mapArcs, DirWalk.weight_append]
        simp only [undirWalkReverse]
        rw [happ]
        cases b <;> simp only [undirToBidirWalk, DirWalk.mapArcs, DirWalk.weight, bidirWeight,
          Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero] at ih ⊢ <;> linarith
    have h1 := dirDist_le_weight (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg pfwd
    have h2 := dirDist_le_weight (bidirSrc G) (bidirDst G) (bidirWeight ε y) hnoNeg pbwd
    have hc := hcancel p
    unfold chebRadius undirDist undirDistOn
    rw [← hpw]
    linarith
  have hpart3_zero : ∀ r : Fin n, chebRadius G ε 0 r = undirDist G ε r.castSucc r.succ := by
    intro r
    have hnoNeg0 := (hpart1 0).mp h0_cons
    have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort Finset.univ
    have hnoU := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn Finset.univ
    have hdist_eq : ∀ u v : Fin (n + 1),
        dirDist (bidirSrc G) (bidirDst G) (bidirWeight ε 0) u v = undirDist G ε u v := by
      intro u v
      apply le_antisymm
      · obtain ⟨p, hnd, hpw⟩ := (dirDist_attained _ _ _ hnoU (hconn u v)).1
        let q := undirToBidirWalk p
        have hle := dirDist_le_weight (bidirSrc G) (bidirDst G) (bidirWeight ε 0) hnoNeg0 q
        have hqw : q.weight (bidirWeight ε 0) = p.weight (fun a => ε a.1.1) := by
          dsimp only [q, undirToBidirWalk]
          rw [DirWalk.weight_mapArcs]
          clear hle hpw hnd q
          induction p with
          | nil _ => rfl
          | cons a _ _ rest ih =>
            rcases a with ⟨e, b⟩
            cases b <;> simp only [DirWalk.weight, Function.comp_apply, bidirWeight, Pi.zero_apply,
              Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero, ih]
        rw [hqw, hpw] at hle; exact hle
      · obtain ⟨q, hnd, hqw⟩ := (dirDist_attained (bidirSrc G) (bidirDst G) (bidirWeight ε 0) hnoNeg0
          (bidir_reachable G hconn u v)).1
        let p := bidirToUndirWalk q
        have hle := dirDist_le_weight _ _ _ hnoU p
        have hpw : p.weight (fun a => ε a.1.1) = q.weight (bidirWeight ε 0) := by
          dsimp only [p, bidirToUndirWalk]
          rw [DirWalk.weight_mapArcs]
          clear hle hqw hnd p
          induction q with
          | nil _ => rfl
          | cons a _ _ rest ih =>
            cases a <;> simp only [DirWalk.weight, Function.comp_apply, bidirWeight, Pi.zero_apply,
              sub_zero, add_zero, ih]
        rw [hpw, hqw] at hle; exact hle
    unfold chebRadius
    rw [hdist_eq r.castSucc r.succ, hdist_eq r.succ r.castSucc]
    unfold undirDist
    rw [undirDistOn_symm (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ε hεnn Finset.univ
        (hconn r.succ r.castSucc)]
    ring
  -- Part 4: nonlinear minimax + shortest-path linear attainment
  have hpart4 : ∀ r : Fin n,
      (⨅ qHat : (G.Edge → ℝ) → ℝ, worstCaseErr G ε r qHat) =
        ENNReal.ofReal (undirDist G ε r.castSucc r.succ) ∧
      (∃ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ) ∧
      (∀ p : DirWalk (undirArcSrc (fun e : G.Edge => e.1.1) (fun e => e.1.2))
          (undirArcDst (fun e : G.Edge => e.1.1) (fun e => e.1.2)) r.castSucc r.succ,
        p.weight (fun a => ε a.1) = undirDist G ε r.castSucc r.succ →
        worstCaseErr G ε r (linEst (undirWalkFlow p)) =
          ENNReal.ofReal (undirDist G ε r.castSucc r.succ)) := by
    intro r
    have hT1 := unbiased_flow_correspondence_and_unconstrained_minimax n hn G hconn ε hε r
    refine ⟨?_, hT1.2.2.2.2.2.2.1, fun p hp => ?_⟩
    · apply le_antisymm
      · obtain ⟨⟨α, hunb, hα⟩, _⟩ := exists_unbiased_shortest_path G hconn ε hεnn r
        calc (⨅ qHat : (G.Edge → ℝ) → ℝ, worstCaseErr G ε r qHat)
            ≤ worstCaseErr G ε r (linEst α) := iInf_le _ (linEst α)
          _ = ENNReal.ofReal (weightedL1 ε α) := worstCaseErr_linEst G ε hεnn r α hunb
          _ = ENNReal.ofReal (undirDist G ε r.castSucc r.succ) := by rw [hα]
      · refine le_iInf fun qHat => ?_
        have h1 : ENNReal.ofReal (chebRadius G ε 0 r) ≤
            ⨆ (q : Fin n → ℝ) (_ : q ∈ FeasibleFlowPolytope G ε 0),
              ENNReal.ofReal |qHat 0 - q r| := by
          rw [← (hpart2 0 h0_cons r).2.2]
          exact iInf_le _ (qHat 0)
        rw [hpart3_zero r] at h1
        exact h1.trans (le_iSup₂_of_le (0 : G.Edge → ℝ) h0_cons le_rfl)
    · obtain ⟨hunb, hwt⟩ := hT1.2.2.2.2.2.2.2 p hp
      rw [worstCaseErr_linEst G ε hεnn r (undirWalkFlow p) hunb, hwt]
  exact ⟨hpart1, hpart2, ⟨hpart3_le, h0_cons, hpart3_zero⟩, hpart4⟩

/-! ### 3. Contracted-Graph Quotient Flow & Universal Conserved Lower Bounds (Theorem 3) -/

lemma sum_nonFY_eq_sum_erase {n : ℕ} (G : SpanGraph n) (f : G.Edge → ℝ) :
    (∑ e : G.NonFYEdge, f e.1) = ∑ e ∈ Finset.univ.erase G.eFY, f e := by
  refine Finset.sum_nbij (fun e : G.NonFYEdge => e.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _; exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ e.1⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he; exact ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩

lemma contractMap_adj_ne {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    contractMap (by omega) r.castSucc ≠ contractMap (by omega) r.succ := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [contractMap, Fin.val_castSucc, Fin.val_succ, r.isLt, ↓reduceDIte] at hval
  by_cases hlt : r.val + 1 < n
  · simp only [hlt, ↓reduceDIte] at hval; omega
  · simp only [hlt, ↓reduceDIte] at hval; omega

/-- Connectivity of `G` descends to connectivity of the contracted multigraph `G' = G / {0, n}`. -/
lemma contracted_connected {n : ℕ} (hn : 1 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected) :
    UndirConnected (contractedSrc G (by omega)) (contractedDst G (by omega)) Finset.univ := by
  have hdesc : ∀ a b : Fin (n + 1),
      UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) Finset.univ a b →
      UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega)) Finset.univ
        (contractMap (by omega) a) (contractMap (by omega) b) := by
    intro a b ⟨p⟩
    induction p with
    | nil x => exact undirReachable_refl _ _ _ _
    | @cons x y z a hs hd rest ih =>
      rcases a with ⟨⟨e, _⟩, b⟩
      by_cases heFY : e = G.eFY
      · subst heFY
        have hsame : contractMap (by omega) x = contractMap (by omega) y := by
          have h0 : contractMap (by omega) (0 : Fin (n + 1)) = ⟨0, by omega⟩ := by
            unfold contractMap; simp [show 0 < n by omega]
          have hn' : contractMap (by omega) (Fin.last n) = ⟨0, by omega⟩ := by
            unfold contractMap; simp
          cases b <;> simp only [undirArcSrc, undirArcDst, SpanGraph.eFY] at hs hd
          · rw [← hs, ← hd, h0, hn']
          · rw [← hs, ← hd, h0, hn']
        rw [hsame]; exact ih
      · let e' : G.NonFYEdge := ⟨e, heFY⟩
        have hstep : UndirReachable (contractedSrc G (by omega)) (contractedDst G (by omega))
            Finset.univ (contractMap (by omega) x) (contractMap (by omega) y) := by
          cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
          · rw [← hs, ← hd]; exact undirReachable_symm (undirReachable_edge _ _ (Finset.mem_univ e'))
          · rw [← hs, ← hd]; exact undirReachable_edge _ _ (Finset.mem_univ e')
        exact undirReachable_trans hstep ih
  intro u v
  have hu : contractMap (by omega) u.castSucc = u := by
    ext; unfold contractMap; simp [u.isLt]
  have hv : contractMap (by omega) v.castSucc = v := by
    ext; unfold contractMap; simp [v.isLt]
  rw [← hu, ← hv]
  exact hdesc u.castSucc v.castSucc (hconn u.castSucc v.castSucc)

/-- Restricting any unbiased linear estimator `α` for period `r` to non-FY edges gives a unit
flow from `π(r - 1)` to `π(r)` in `G' = G / {0, n}`. -/
lemma contracted_unitFlow_of_unbiased {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n)
    (r : Fin n) (α : G.Edge → ℝ) (hunb : IsUnbiased G r α) :
    IsUnitFlowOn (contractedSrc G (by omega)) (contractedDst G (by omega))
      (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)
      (fun e : G.NonFYEdge => α e.1) := by
  have hflow := (isUnbiased_iff_isUnitFlow G r α).mp hunb
  intro w
  change ((∑ e : G.NonFYEdge, if contractMap (by omega) e.1.1.1 = w then α e.1 else 0) -
      (∑ e : G.NonFYEdge, if contractMap (by omega) e.1.1.2 = w then α e.1 else 0)) =
    (if w = contractMap (by omega) r.castSucc then (1 : ℝ) else 0) -
    (if w = contractMap (by omega) r.succ then 1 else 0)
  have hsum_nonFY : ∀ f : G.Edge → ℝ,
      (∑ e : G.NonFYEdge, f e.1) = (∑ e : G.Edge, f e) - f G.eFY := by
    intro f
    rw [sum_nonFY_eq_sum_erase G f, Finset.sum_erase_eq_sub (Finset.mem_univ G.eFY)]
  have h0_eq : contractMap (by omega) (0 : Fin (n + 1)) = ⟨0, by omega⟩ := by
    unfold contractMap; simp [show 0 < n by omega]
  have hlast_eq : contractMap (by omega) (Fin.last n) = ⟨0, by omega⟩ := by
    unfold contractMap; simp
  by_cases hw0 : w = ⟨0, by omega⟩
  · subst hw0
    have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hpred : ∀ v : Fin (n + 1),
        (contractMap (by omega) v = ⟨0, by omega⟩) ↔ (v = 0 ∨ v = Fin.last n) := by
      intro v; unfold contractMap
      by_cases hlt : v.val < n
      · simp only [hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
      · simp only [hlt, ↓reduceDIte, true_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    have hsplit : ∀ (f : G.Edge → Fin (n + 1)),
        (∑ e : G.Edge, if contractMap (by omega) (f e) = ⟨0, by omega⟩ then α e else 0) =
        (∑ e : G.Edge, if f e = 0 then α e else 0) +
        (∑ e : G.Edge, if f e = Fin.last n then α e else 0) := by
      intro f
      rw [← Finset.sum_add_distrib]
      congr 1; ext e
      simp only [hpred]
      by_cases h1 : f e = 0 <;> by_cases h2 : f e = Fin.last n
      · exact absurd (h1.symm.trans h2) h0ne
      · simp [h1, h2, show (0 : Fin (n + 1)) ≠ Fin.last n from h0ne]
      · simp [h1, h2, show Fin.last n ≠ (0 : Fin (n + 1)) from h0ne.symm]
      · simp [h1, h2]
    rw [hsum_nonFY (fun e => if contractMap (by omega) e.1.1 = ⟨0, by omega⟩ then α e else 0),
        hsum_nonFY (fun e => if contractMap (by omega) e.1.2 = ⟨0, by omega⟩ then α e else 0)]
    have hfy1 : (if contractMap (by omega) G.eFY.1.1 = ⟨0, by omega⟩ then α G.eFY else 0) = α G.eFY := by
      simp [SpanGraph.eFY, h0_eq]
    have hfy2 : (if contractMap (by omega) G.eFY.1.2 = ⟨0, by omega⟩ then α G.eFY else 0) = α G.eFY := by
      simp [SpanGraph.eFY, hlast_eq]
    rw [hfy1, hfy2, hsplit (fun e => e.1.1), hsplit (fun e => e.1.2)]
    have hf0 := hflow 0
    have hfn := hflow (Fin.last n)
    have hcast_ne_last : r.castSucc ≠ Fin.last n := Fin.castSucc_lt_last r |>.ne
    have hsucc_ne_zero : r.succ ≠ 0 := Fin.succ_ne_zero r
    have hrc : (⟨0, by omega⟩ = contractMap (by omega) r.castSucc) ↔ (0 = r.castSucc) := by
      rw [eq_comm, hpred, eq_comm (a := (0 : Fin (n + 1)))]
      simp [hcast_ne_last]
    have hrs : (⟨0, by omega⟩ = contractMap (by omega) r.succ) ↔ (Fin.last n = r.succ) := by
      rw [eq_comm, hpred, eq_comm (a := Fin.last n)]
      simp [hsucc_ne_zero]
    simp only [hrc, hrs]
    have hzero_s : (0 = r.succ) ↔ False := by simp [hsucc_ne_zero.symm]
    have hlast_c : (Fin.last n = r.castSucc) ↔ False := by simp [hcast_ne_last.symm]
    simp only [hzero_s, hlast_c, ↓reduceIte] at hf0 hfn
    linarith
  · have hw_val_pos : 0 < w.val := by
      by_contra h0; apply hw0; ext; simp; omega
    have hpred : ∀ v : Fin (n + 1), (contractMap (by omega) v = w) ↔ v = w.castSucc := by
      intro v; unfold contractMap
      by_cases hlt : v.val < n
      · simp only [hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc]
      · simp only [hlt, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc]; omega
    rw [hsum_nonFY (fun e => if contractMap (by omega) e.1.1 = w then α e else 0),
        hsum_nonFY (fun e => if contractMap (by omega) e.1.2 = w then α e else 0)]
    have hfy1 : (if contractMap (by omega) G.eFY.1.1 = w then α G.eFY else 0) = 0 := by
      simp [SpanGraph.eFY, h0_eq, Ne.symm hw0]
    have hfy2 : (if contractMap (by omega) G.eFY.1.2 = w then α G.eFY else 0) = 0 := by
      simp [SpanGraph.eFY, hlast_eq, Ne.symm hw0]
    rw [hfy1, hfy2, sub_zero, sub_zero]
    simp_rw [hpred]
    have hfw := hflow w.castSucc
    have hrc : (w = contractMap (by omega) r.castSucc) ↔ w.castSucc = r.castSucc := by
      rw [eq_comm, hpred, eq_comm]
    have hrs : (w = contractMap (by omega) r.succ) ↔ w.castSucc = r.succ := by
      rw [eq_comm, hpred, eq_comm]
    simp only [hrc, hrs]
    exact hfw

/-- Non-negative weight version of Theorem 3(2): valid for all `ε ≥ 0` (used directly in Theorem 4). -/
lemma contracted_lower_bound_nonneg {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e) (α : Fin n → G.Edge → ℝ) (hfeas : IsFeasibleFrac G α) :
    ε G.eFY ≤ (∑ r : Fin n, ε G.eFY * |α r G.eFY|) ∧
    (∀ r : Fin n,
      contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) ≤
        ∑ e : G.NonFYEdge, ε e.1 * |α r e.1|) ∧
    ε G.eFY + (∑ r : Fin n, contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) ≤
      ∑ r : Fin n, weightedL1 ε (α r) := by
  have hfy_sum : (∑ r : Fin n, α r G.eFY) = 1 := by
    simpa using (isConservedLin_iff G α).mp hfeas.2 G.eFY
  have hfy_bound : ε G.eFY ≤ ∑ r : Fin n, ε G.eFY * |α r G.eFY| := by
    rw [← Finset.mul_sum]
    have habs : (1 : ℝ) ≤ ∑ r : Fin n, |α r G.eFY| := by
      calc (1 : ℝ) = |∑ r : Fin n, α r G.eFY| := by rw [hfy_sum, abs_one]
        _ ≤ ∑ r : Fin n, |α r G.eFY| := Finset.abs_sum_le_sum_abs _ _
    nlinarith [hε G.eFY]
  have hrow : ∀ r : Fin n,
      contractedDist G ε (by omega)
        (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) ≤
        ∑ e : G.NonFYEdge, ε e.1 * |α r e.1| := by
    intro r
    exact undirDistOn_le_unitFlow_weightedL1 (contractedSrc G (by omega))
      (contractedDst G (by omega)) (fun e => ε e.1) (fun e => hε e.1)
      (contracted_connected (by omega) G hconn)
      (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)
      (fun e => α r e.1) (contracted_unitFlow_of_unbiased hn G r (α r) (hfeas.1 r))
  have hsplit_row : ∀ r : Fin n,
      weightedL1 ε (α r) = ε G.eFY * |α r G.eFY| + ∑ e : G.NonFYEdge, ε e.1 * |α r e.1| := by
    intro r
    unfold weightedL1
    rw [sum_nonFY_eq_sum_erase G (fun e => ε e * |α r e|)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ G.eFY)).symm
  have htot : ε G.eFY + (∑ r : Fin n, contractedDist G ε (by omega)
      (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) ≤
      ∑ r : Fin n, weightedL1 ε (α r) := by
    simp_rw [hsplit_row, Finset.sum_add_distrib]
    exact add_le_add hfy_bound (Finset.sum_le_sum fun r _ => hrow r)
  exact ⟨hfy_bound, hrow, htot⟩

/-- Non-negative weight comparison chain `OPT_free ≤ OPT_frac ≤ OPT_int ≤ OPT_tree` (requires
only `ε ≥ 0` and connectivity). -/
lemma opt_chain_nonneg {n : ℕ} (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e, 0 ≤ ε e) :
    (∃ T : Finset G.Edge, IsFYSpanningTree G T ∧ treeCost G ε (by omega) T = optTree G ε (by omega)) ∧
    optFree G ε (by omega) ≤ optFrac G ε (by omega) ∧
    optFrac G ε (by omega) ≤ optInt G ε (by omega) ∧
    optInt G ε (by omega) ≤ optTree G ε (by omega) := by
  have hfin : ({T : Finset G.Edge | IsFYSpanningTree G T}).Finite := Set.toFinite _
  obtain ⟨T0, hT0⟩ := exists_fySpanningTree (by omega) G hconn
  have hST_ne : hfin.toFinset.Nonempty := ⟨T0, hfin.mem_toFinset.mpr hT0⟩
  obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ := Finset.exists_min_image hfin.toFinset
    (treeCost G ε (by omega)) hST_ne
  have hTstar : IsFYSpanningTree G Tstar := hfin.mem_toFinset.mp hTstar_mem
  have hoptTree_eq : treeCost G ε (by omega) Tstar = optTree G ε (by omega) := by
    unfold optTree
    have hbdd : BddBelow {c : ℝ | ∃ T, IsFYSpanningTree G T ∧ treeCost G ε (by omega) T = c} :=
      ⟨treeCost G ε (by omega) Tstar, fun c ⟨T, hT, hc⟩ =>
        hc ▸ hTstar_min T (hfin.mem_toFinset.mpr hT)⟩
    apply le_antisymm
    · exact le_csInf ⟨treeCost G ε (by omega) Tstar, Tstar, hTstar, rfl⟩
        (fun c ⟨T, hT, hc⟩ => hc ▸ hTstar_min T (hfin.mem_toFinset.mpr hT))
    · exact csInf_le hbdd ⟨Tstar, hTstar, rfl⟩
  have hT_feas : ∀ T, IsFYSpanningTree G T →
      IsFeasibleInt G (treeFlowEst G T) ∧
      maxRowErr (by omega) ε (fun r e => (treeFlowEst G T r e : ℝ)) = treeCost G ε (by omega) T := by
    intro T hT
    obtain ⟨hu, hc, _, hm⟩ := treeFlowEst_feasible (by omega) G hT ε
    exact ⟨⟨fun r => (isUnbiased_iff_isUnitFlow G r _).mpr (hu r),
      (isConservedLin_iff G _).mpr hc⟩, hm⟩
  have hmax_nn : ∀ (α : Fin n → G.Edge → ℝ), 0 ≤ maxRowErr (by omega) ε α := fun α =>
    le_trans (weightedL1_nonneg ε hε (α ⟨0, by omega⟩))
      (Finset.le_sup' (fun r : Fin n => weightedL1 ε (α r)) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
  have hbdd_frac : BddBelow {c : ℝ | ∃ α, IsFeasibleFrac G α ∧ maxRowErr (by omega) ε α = c} :=
    ⟨0, by rintro c ⟨α, _, rfl⟩; exact hmax_nn α⟩
  have hbdd_int : BddBelow {c : ℝ | ∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
      maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) = c} :=
    ⟨0, by rintro c ⟨β, _, rfl⟩; exact hmax_nn (fun r e => (β r e : ℝ))⟩
  have hne_int : ({c : ℝ | ∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
      maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) = c}).Nonempty :=
    ⟨treeCost G ε (by omega) Tstar, treeFlowEst G Tstar, (hT_feas Tstar hTstar).1,
      (hT_feas Tstar hTstar).2⟩
  have hne_frac : ({c : ℝ | ∃ α, IsFeasibleFrac G α ∧ maxRowErr (by omega) ε α = c}).Nonempty :=
    ⟨treeCost G ε (by omega) Tstar, fun r e => (treeFlowEst G Tstar r e : ℝ),
      (hT_feas Tstar hTstar).1, (hT_feas Tstar hTstar).2⟩
  have hfree_le_frac : optFree G ε (by omega) ≤ optFrac G ε (by omega) := by
    rw [optFree_eq_sup_undirDist (by omega) G hconn ε hε]
    unfold optFrac
    refine le_csInf hne_frac ?_
    rintro c ⟨α, hα, rfl⟩
    refine Finset.sup'_le _ _ fun r _ => ?_
    exact ((exists_unbiased_shortest_path G hconn ε hε r).2 (α r) (hα.1 r)).trans
      (Finset.le_sup' (fun s : Fin n => weightedL1 ε (α s)) (Finset.mem_univ r))
  have hfrac_le_int : optFrac G ε (by omega) ≤ optInt G ε (by omega) := by
    unfold optFrac optInt
    refine le_csInf hne_int ?_
    rintro c ⟨β, hβ, rfl⟩
    exact csInf_le hbdd_frac ⟨fun r e => (β r e : ℝ), hβ, rfl⟩
  have hint_le_tree : optInt G ε (by omega) ≤ optTree G ε (by omega) := by
    rw [← hoptTree_eq]
    unfold optInt
    exact csInf_le hbdd_int ⟨treeFlowEst G Tstar, (hT_feas Tstar hTstar).1,
      (hT_feas Tstar hTstar).2⟩
  exact ⟨⟨Tstar, hTstar, hoptTree_eq⟩, hfree_le_frac, hfrac_le_int, hint_le_tree⟩

/-- Theorem 3 (Universal Lower Bounds & Existence of Conserved Optima). -/
theorem universal_lower_bounds_and_conserved_optima_existence
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε : G.Edge → ℝ) (hε : ∀ e : G.Edge, 0 ≤ ε e) :
    ((∃ T : Finset G.Edge, IsFYSpanningTree G T) ∧
      (∀ T : Finset G.Edge, IsFYSpanningTree G T →
        IsFeasibleInt G (treeFlowEst G T) ∧
        (∀ (r : Fin n) (e : G.Edge), treeFlowEst G T r e ∈ ({-1, 0, 1} : Set ℤ)) ∧
        maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε (fun r e => (treeFlowEst G T r e : ℝ)) =
          treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T) ∧
      (∃ T : Finset G.Edge, IsFYSpanningTree G T ∧
        treeCost G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T =
          optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
      optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
        optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
      ((∀ e : G.Edge, 0 < ε e) →
        (∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧
          maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε α =
            optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        (∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
          maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ε (fun r e => (β r e : ℝ)) =
            optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)))) ∧
    (∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α →
      ε G.eFY ≤ (∑ r : Fin n, ε G.eFY * |α r G.eFY|) ∧
      ∀ r : Fin n,
        IsUnitFlowOn (contractedSrc G (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          (contractedDst G (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)
          (fun e : G.NonFYEdge => α r e.1) ∧
        0 ≤ contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ) ∧
        ((∀ e : G.Edge, 0 < ε e) →
          0 < contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
            (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) ∧
        contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ) ≤
          ∑ e : G.NonFYEdge, ε e.1 * |α r e.1|) ∧
    max (optFree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
      ((ε G.eFY + ∑ r : Fin n, contractedDist G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.castSucc)
          (contractMap (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r.succ)) / (n : ℝ)) ≤
      optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) := by
  have hεnn : ∀ e, 0 ≤ ε e := hε
  obtain ⟨⟨Tstar, hTstar, hoptTree_eq⟩, hfree_frac, hfrac_int, hint_tree⟩ :=
    opt_chain_nonneg hn G hconn ε hεnn
  have hT_all : ∀ T : Finset G.Edge, IsFYSpanningTree G T →
      IsFeasibleInt G (treeFlowEst G T) ∧
      (∀ (r : Fin n) (e : G.Edge), treeFlowEst G T r e ∈ ({-1, 0, 1} : Set ℤ)) ∧
      maxRowErr (by omega) ε (fun r e => (treeFlowEst G T r e : ℝ)) =
        treeCost G ε (by omega) T := by
    intro T hT
    obtain ⟨hu, hc, hv, hm⟩ := treeFlowEst_feasible (by omega) G hT ε
    exact ⟨⟨fun r => (isUnbiased_iff_isUnitFlow G r _).mpr (hu r),
      (isConservedLin_iff G _).mpr hc⟩, hv, hm⟩
  -- Attainment of `optFrac` and `optInt` under strictly positive weights `ε > 0`
  have hatt_pos : (∀ e : G.Edge, 0 < ε e) →
      (∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧
        maxRowErr (by omega) ε α = optFrac G ε (by omega)) ∧
      (∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
        maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) = optInt G ε (by omega)) := by
    intro hεpos
    -- Continuity of `maxRowErr` and `weightedL1`
    have hcont_w : ∀ r : Fin n, Continuous (fun α : Fin n → G.Edge → ℝ => weightedL1 ε (α r)) := by
      intro r
      unfold weightedL1
      refine continuous_finsetSum _ fun e _ => ?_
      exact continuous_const.mul (continuous_abs.comp ((continuous_apply e).comp (continuous_apply r)))
    have hcont_max : Continuous (maxRowErr (G := G) (by omega) ε) := by
      unfold maxRowErr
      have hgen : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
          Continuous (fun α : Fin n → G.Edge → ℝ => S.sup' hS fun r => weightedL1 ε (α r)) := by
        intro S
        induction S using Finset.induction with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | @insert a S hna ih =>
          intro _
          by_cases hSne : S.Nonempty
          · have heq : (fun α : Fin n → G.Edge → ℝ =>
                (insert a S).sup' (Finset.insert_nonempty a S) fun r => weightedL1 ε (α r)) =
                fun α => max (weightedL1 ε (α a)) (S.sup' hSne fun r => weightedL1 ε (α r)) := by
              ext α; exact Finset.sup'_insert hSne (fun r => weightedL1 ε (α r))
            rw [heq]; exact (hcont_w a).max (ih hSne)
          · have hS_eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
            subst hS_eq
            simpa using hcont_w a
      exact hgen Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    -- Minimum positive weight `εMin`
    have hEne : (Finset.univ : Finset G.Edge).Nonempty := ⟨G.eFY, Finset.mem_univ _⟩
    set εMin := Finset.univ.inf' hEne ε
    have hεMin_pos : 0 < εMin := by
      rw [Finset.lt_inf'_iff]; intro e _; exact hεpos e
    have hεMin_le : ∀ e : G.Edge, εMin ≤ ε e := fun e => Finset.inf'_le ε (Finset.mem_univ e)
    set C := treeCost G ε (by omega) Tstar
    set B := C / εMin
    have hsub_bound : ∀ (α : Fin n → G.Edge → ℝ), maxRowErr (by omega) ε α ≤ C →
        ∀ (r : Fin n) (e : G.Edge), |α r e| ≤ B := by
      intro α hle r e
      have hr : weightedL1 ε (α r) ≤ C :=
        (Finset.le_sup' (fun s : Fin n => weightedL1 ε (α s)) (Finset.mem_univ r)).trans hle
      have he : ε e * |α r e| ≤ weightedL1 ε (α r) :=
        Finset.single_le_sum (f := fun x : G.Edge => ε x * |α r x|)
          (fun x _ => mul_nonneg (hεnn x) (abs_nonneg _)) (Finset.mem_univ e)
      have h1 : εMin * |α r e| ≤ C := by
        calc εMin * |α r e| ≤ ε e * |α r e| := mul_le_mul_of_nonneg_right (hεMin_le e) (abs_nonneg _)
          _ ≤ C := he.trans hr
      exact (le_div_iff₀ hεMin_pos).mpr (by linarith)
    -- Attainment of `optFrac` via compactness of the sublevel set `K`
    have hatt_frac : ∃ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α ∧
        maxRowErr (by omega) ε α = optFrac G ε (by omega) := by
      let K : Set (Fin n → G.Edge → ℝ) := {α | IsFeasibleFrac G α ∧ maxRowErr (by omega) ε α ≤ C}
      have hK_ne : K.Nonempty :=
        ⟨fun r e => (treeFlowEst G Tstar r e : ℝ), (hT_all Tstar hTstar).1, (hT_all Tstar hTstar).2.2.le⟩
      have hK_closed : IsClosed K := by
        have hfeas_closed : IsClosed {α : Fin n → G.Edge → ℝ | IsFeasibleFrac G α} := by
          have heq : {α : Fin n → G.Edge → ℝ | IsFeasibleFrac G α} =
              (⋂ (r : Fin n) (w : Fin (n + 1)), {α |
                (∑ e : G.Edge, if e.1.1 = w then α r e else 0) -
                (∑ e : G.Edge, if e.1.2 = w then α r e else 0) =
                (if w = r.castSucc then (1 : ℝ) else 0) - (if w = r.succ then 1 else 0)}) ∩
              (⋂ (e : G.Edge), {α | (∑ r : Fin n, α r e) = if e = G.eFY then 1 else 0}) := by
            ext α
            simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, IsFeasibleFrac,
              isUnbiased_iff_isUnitFlow, isConservedLin_iff, IsUnitFlow, IsUnitFlowOn]
          rw [heq]
          refine IsClosed.inter (isClosed_iInter fun r => isClosed_iInter fun w => ?_)
            (isClosed_iInter fun e => ?_)
          · refine isClosed_eq ((continuous_finset_sum _ fun e _ => ?_).sub
              (continuous_finset_sum _ fun e _ => ?_)) continuous_const
            · by_cases h : e.1.1 = w <;> simp only [h, ↓reduceIte]
              · exact (continuous_apply e).comp (continuous_apply r)
              · exact continuous_const
            · by_cases h : e.1.2 = w <;> simp only [h, ↓reduceIte]
              · exact (continuous_apply e).comp (continuous_apply r)
              · exact continuous_const
          · exact isClosed_eq (continuous_finset_sum _ fun r _ =>
              (continuous_apply e).comp (continuous_apply r)) continuous_const
        exact hfeas_closed.inter (isClosed_le hcont_max continuous_const)
      have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : G.Edge =>
          Set.Icc (-B) B := by
        intro α hα r _ e _
        exact abs_le.mp (hsub_bound α hα.2 r e)
      have hbox_compact : IsCompact (Set.pi Set.univ fun _ : Fin n =>
          Set.pi Set.univ fun _ : G.Edge => Set.Icc (-B) B) :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
      obtain ⟨αstar, hαstarK, hαstar_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_max.continuousOn
      refine ⟨αstar, hαstarK.1, ?_⟩
      have hmin_all : ∀ α, IsFeasibleFrac G α → maxRowErr (by omega) ε αstar ≤ maxRowErr (by omega) ε α := by
        intro α hα
        by_cases hle : maxRowErr (by omega) ε α ≤ C
        · exact hαstar_min ⟨hα, hle⟩
        · exact hαstarK.2.trans (le_of_not_ge hle)
      unfold optFrac
      apply le_antisymm
      · exact le_csInf ⟨maxRowErr (by omega) ε αstar, αstar, hαstarK.1, rfl⟩
          (fun c ⟨α, hα, hc⟩ => hc ▸ hmin_all α hα)
      · exact csInf_le ⟨maxRowErr (by omega) ε αstar, fun c ⟨α, hα, hc⟩ => hc ▸ hmin_all α hα⟩
          ⟨αstar, hαstarK.1, rfl⟩
    -- Attainment of `optInt` via finiteness of the integer box
    have hatt_int : ∃ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β ∧
        maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) = optInt G ε (by omega) := by
      classical
      set M : ℤ := Int.ceil B
      let S_Z : Set (Fin n → G.Edge → ℤ) :=
        {β | IsFeasibleInt G β ∧ maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) ≤ C}
      have hSZ_sub : S_Z ⊆ Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : G.Edge =>
          (Finset.Icc (-M) M : Set ℤ) := by
        intro β hβ r _ e _
        have habs := hsub_bound (fun r e => (β r e : ℝ)) hβ.2 r e
        have hM : B ≤ (M : ℝ) := Int.le_ceil B
        have h1 : (β r e : ℝ) ≤ (M : ℝ) := (le_abs_self _).trans (habs.trans hM)
        have h2 : (-M : ℝ) ≤ (β r e : ℝ) := by linarith [(neg_le_abs (β r e : ℝ)).trans (habs.trans hM)]
        have hi1 : β r e ≤ M := by exact_mod_cast h1
        have hi2 : -M ≤ β r e := by exact_mod_cast h2
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hi2, hi1⟩)
      have hbox_fin : (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : G.Edge =>
          (Finset.Icc (-M) M : Set ℤ)).Finite :=
        Set.Finite.pi fun _ => Set.Finite.pi fun _ => Finset.finite_toSet _
      have hSZ_fin : S_Z.Finite := hbox_fin.subset hSZ_sub
      have hSZ_ne : hSZ_fin.toFinset.Nonempty := by
        refine ⟨treeFlowEst G Tstar, hSZ_fin.mem_toFinset.mpr ⟨(hT_all Tstar hTstar).1, (hT_all Tstar hTstar).2.2.le⟩⟩
      obtain ⟨βstar, hβstar_mem, hβstar_min⟩ := Finset.exists_min_image hSZ_fin.toFinset
        (fun β : Fin n → G.Edge → ℤ => maxRowErr (by omega) ε (fun r e => (β r e : ℝ))) hSZ_ne
      have hβstarS : βstar ∈ S_Z := hSZ_fin.mem_toFinset.mp hβstar_mem
      have hmin_all : ∀ β : Fin n → G.Edge → ℤ, IsFeasibleInt G β →
          maxRowErr (by omega) ε (fun r e => (βstar r e : ℝ)) ≤
          maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) := by
        intro β hβ
        by_cases hle : maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) ≤ C
        · exact hβstar_min β (hSZ_fin.mem_toFinset.mpr ⟨hβ, hle⟩)
        · exact hβstarS.2.trans (le_of_not_ge hle)
      refine ⟨βstar, hβstarS.1, ?_⟩
      unfold optInt
      apply le_antisymm
      · exact le_csInf ⟨maxRowErr (by omega) ε (fun r e => (βstar r e : ℝ)), βstar, hβstarS.1, rfl⟩
          (fun c ⟨β, hβ, hc⟩ => hc ▸ hmin_all β hβ)
      · exact csInf_le ⟨maxRowErr (by omega) ε (fun r e => (βstar r e : ℝ)),
          fun c ⟨β, hβ, hc⟩ => hc ▸ hmin_all β hβ⟩ ⟨βstar, hβstarS.1, rfl⟩
    exact ⟨hatt_frac, hatt_int⟩
  -- Part 2 & Part 3 (valid for all non-negative weights `ε ≥ 0`)
  have hpart2 : ∀ α : Fin n → G.Edge → ℝ, IsFeasibleFrac G α →
      ε G.eFY ≤ (∑ r : Fin n, ε G.eFY * |α r G.eFY|) ∧
      ∀ r : Fin n,
        IsUnitFlowOn (contractedSrc G (by omega)) (contractedDst G (by omega))
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)
          (fun e : G.NonFYEdge => α r e.1) ∧
        0 ≤ contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) ∧
        ((∀ e : G.Edge, 0 < ε e) →
          0 < contractedDist G ε (by omega)
            (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) ∧
        contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) ≤
          ∑ e : G.NonFYEdge, ε e.1 * |α r e.1| := by
    intro α hα
    obtain ⟨hfy, hrow, _⟩ := contracted_lower_bound_nonneg hn G hconn ε hεnn α hα
    refine ⟨hfy, fun r => ⟨contracted_unitFlow_of_unbiased hn G r (α r) (hα.1 r), ?_, ?_, hrow r⟩⟩
    · have : Fintype (Finset.univ : Finset G.NonFYEdge) := Finset.fintypeCoeSort Finset.univ
      have hno := undir_noNegCycle (contractedSrc G (by omega)) (contractedDst G (by omega))
        (fun e => ε e.1) (fun e => hεnn e.1) Finset.univ
      obtain ⟨p, _, hpw⟩ := (dirDist_attained _ _ _ hno (contracted_connected (by omega) G hconn _ _)).1
      unfold contractedDist undirDistOn
      rw [← hpw]
      exact undirWalk_weight_nonneg (fun e : (Finset.univ : Finset G.NonFYEdge) => ε e.1.1)
        (fun e => hεnn e.1.1) p
    · intro hεpos
      exact undirDistOn_pos (contractedSrc G (by omega)) (contractedDst G (by omega))
        (fun e => ε e.1) (fun e => hεpos e.1) Finset.univ
        (contracted_connected (by omega) G hconn _ _) (contractMap_adj_ne hn r)
  have hpart3 : max (optFree G ε (by omega))
      ((ε G.eFY + ∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) / (n : ℝ)) ≤
      optFrac G ε (by omega) := by
    refine max_le hfree_frac ?_
    unfold optFrac
    refine le_csInf
      ⟨treeCost G ε (by omega) Tstar, fun r e => (treeFlowEst G Tstar r e : ℝ),
        (hT_all Tstar hTstar).1, (hT_all Tstar hTstar).2.2⟩ ?_
    rintro c ⟨α, hα, rfl⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    obtain ⟨_, _, htot⟩ := contracted_lower_bound_nonneg hn G hconn ε hεnn α hα
    have hsum_le : (∑ r : Fin n, weightedL1 ε (α r)) ≤
        (n : ℝ) * maxRowErr (by omega) ε α := by
      calc (∑ r : Fin n, weightedL1 ε (α r))
          ≤ ∑ _ : Fin n, maxRowErr (by omega) ε α :=
            Finset.sum_le_sum fun r _ =>
              Finset.le_sup' (fun s : Fin n => weightedL1 ε (α s)) (Finset.mem_univ r)
        _ = (n : ℝ) * maxRowErr (by omega) ε α := by simp
    linarith
  exact ⟨⟨⟨Tstar, hTstar⟩, hT_all, ⟨Tstar, hTstar, hoptTree_eq⟩,
      hfree_frac, hfrac_int, hint_tree, hatt_pos⟩, hpart2, hpart3⟩

end IntervalFlowRoundingGap
