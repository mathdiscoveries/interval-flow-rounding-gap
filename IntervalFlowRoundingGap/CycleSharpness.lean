/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.BridgeRelief
public import IntervalFlowRoundingGap.ContractedMst
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Cycle Sharpness, Nonlinear Conserved Lower Bound, and Price of Conservation Dichotomy
(`IntervalFlowRoundingGap.CycleSharpness`)

Proves Compared Theorems 5 and 6, both for `n ≥ 2`:
- `cycle_sharpness_and_nonlinear_conserved_bound` (Theorem 5 / Main Theorem B): exact values
  `OPT_int = OPT_tree = M + n - 1` and `OPT_frac = (M + 2(n - 1)) / n` on `C_{n+1}` (unit atomic
  widths, `M > 0`), `cycleEqualSplit` the unique unbiased conserved linear minimizer, matching
  arbitrary-nonlinear conserved lower bound, exact supremum `= n` over all connected `(G, ε > 0)`,
  and exact attainment `= n` at zero atomic weights.
- `price_of_conservation_dichotomy` (Theorem 6): for connected `G` with fixed positive non-FY
  half-widths, as `M = ε eFY → ∞`, divergence `OPT_frac / OPT_free → ∞` when `eFY` is not a bridge vs
  convergence `→ 1` when `eFY` is a bridge, plus the exact `C_{n+1}` ratio `M / n + 2 - 2 / n` (unit
  atomic widths, `M > 0`), the `(4, 1000)` witness `503 / 2`, and the `M → 0⁺` limit `2 - 2 / n`.
-/

@[expose] public section

namespace IntervalFlowRoundingGap

open Filter Topology
open scoped ENNReal

/-! ### 1. Structural Lemmas for the Cycle Span Graph `C_{n+1}` -/

lemma cycleAtomicEdge_ne_eFY (n : ℕ) (hn : 2 ≤ n) (s : Fin n) :
    cycleAtomicEdge n hn s ≠ (cycleSpanGraph n hn).eFY := by
  intro h
  have hval := congrArg (fun e : (cycleSpanGraph n hn).Edge => (e.1.1.val, e.1.2.val)) h
  simp only [cycleAtomicEdge, SpanGraph.eFY, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
    Fin.val_last, Prod.mk.injEq] at hval
  omega

lemma cycleAtomicEdge_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (cycleAtomicEdge n hn) := by
  intro s₁ s₂ h
  have hval := congrArg (fun e : (cycleSpanGraph n hn).Edge => e.1.1.val) h
  simp only [cycleAtomicEdge, Fin.val_castSucc] at hval
  exact Fin.ext hval

lemma cycleSpanGraph_edge_cases (n : ℕ) (hn : 2 ≤ n) (e : (cycleSpanGraph n hn).Edge) :
    e = (cycleSpanGraph n hn).eFY ∨ ∃ s : Fin n, e = cycleAtomicEdge n hn s := by
  rcases e with ⟨p, hp⟩
  simp only [cycleSpanGraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with rfl | ⟨s, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, rfl⟩

lemma sum_cycleSpanGraph_edges (n : ℕ) (hn : 2 ≤ n) (f : (cycleSpanGraph n hn).Edge → ℝ) :
    (∑ e : (cycleSpanGraph n hn).Edge, f e) =
      f (cycleSpanGraph n hn).eFY + ∑ s : Fin n, f (cycleAtomicEdge n hn s) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cycleSpanGraph n hn).eFY)]
  congr 1
  symm
  refine Finset.sum_nbij (fun s : Fin n => cycleAtomicEdge n hn s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s _
    exact Finset.mem_erase.mpr ⟨cycleAtomicEdge_ne_eFY n hn s, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ h
    exact cycleAtomicEdge_injective n hn h
  · intro e he
    have hne : e ≠ (cycleSpanGraph n hn).eFY := (Finset.mem_erase.mp he).1
    rcases cycleSpanGraph_edge_cases n hn e with rfl | ⟨s, rfl⟩
    · exact absurd rfl hne
    · exact ⟨s, Finset.mem_univ s, rfl⟩

lemma cycleSpanGraph_isConnected (n : ℕ) (hn : 2 ≤ n) : (cycleSpanGraph n hn).IsConnected := by
  have h0v : ∀ k : ℕ, (hk : k ≤ n) →
      UndirReachable (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
        (fun e => e.1.2) Finset.univ 0 ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact undirReachable_refl _ _ _ 0
    | succ m ih =>
      intro hm
      have hedge : UndirReachable (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
          (fun e => e.1.2) Finset.univ ⟨m, by omega⟩ ⟨m + 1, by omega⟩ :=
        undirReachable_edge (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
          (fun e => e.1.2) (Finset.mem_univ (cycleAtomicEdge n hn ⟨m, by omega⟩))
      exact undirReachable_trans (ih (by omega)) hedge
  intro u v
  exact undirReachable_trans (undirReachable_symm (h0v u.val (Nat.le_of_lt_succ u.isLt)))
    (h0v v.val (Nat.le_of_lt_succ v.isLt))

/-- 1D cycle-space parametrization of unbiased linear estimators on `C_{n+1}`. -/
lemma cycle_unbiased_iff (n : ℕ) (hn : 2 ≤ n) (r : Fin n)
    (α : (cycleSpanGraph n hn).Edge → ℝ) :
    IsUnbiased (cycleSpanGraph n hn) r α ↔
      ∀ s : Fin n, α (cycleAtomicEdge n hn s) =
        (if s = r then (1 : ℝ) else 0) - α (cycleSpanGraph n hn).eFY := by
  constructor
  · intro hunb s
    let q : Fin n → ℝ := fun k => if k = s then 1 else 0
    have hspec := hunb q
    have hfy : spanVal q (cycleSpanGraph n hn).eFY.1 = 1 := by
      simp [spanVal, SpanGraph.eFY, cumPotential, q]
    have hatom : ∀ t : Fin n, spanVal q (cycleAtomicEdge n hn t).1 = if t = s then 1 else 0 := by
      intro t
      have hs := cumPotential_succ q t
      change cumPotential q t.succ - cumPotential q t.castSucc = _
      rw [hs]
    have hlin : linEst α (fun e => spanVal q e.1) =
        α (cycleSpanGraph n hn).eFY + α (cycleAtomicEdge n hn s) := by
      unfold linEst
      rw [sum_cycleSpanGraph_edges n hn]
      dsimp only
      rw [hfy, mul_one]
      congr 1
      rw [Finset.sum_eq_single s]
      · rw [hatom s, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
      · intro t _ hne; rw [hatom t, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hlin] at hspec
    have hqr : q r = if s = r then (1 : ℝ) else 0 := by simp [q, eq_comm]
    rw [hqr] at hspec
    linarith
  · intro hparam q
    unfold linEst
    rw [sum_cycleSpanGraph_edges n hn]
    dsimp only
    have hfy : spanVal q (cycleSpanGraph n hn).eFY.1 = ∑ s : Fin n, q s := by
      simp [spanVal, SpanGraph.eFY, cumPotential]
    have hatom : ∀ s : Fin n, spanVal q (cycleAtomicEdge n hn s).1 = q s := fun s =>
      cumPotential_succ q s
    rw [hfy]
    simp_rw [hatom, hparam, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsel : (∑ s : Fin n, (if s = r then (1 : ℝ) else 0) * q s) = q r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hsel]
    ring

lemma cycle_isFeasibleFrac_iff (n : ℕ) (hn : 2 ≤ n)
    (α : Fin n → (cycleSpanGraph n hn).Edge → ℝ) :
    IsFeasibleFrac (cycleSpanGraph n hn) α ↔
      (∀ (r s : Fin n), α r (cycleAtomicEdge n hn s) =
        (if s = r then (1 : ℝ) else 0) - α r (cycleSpanGraph n hn).eFY) ∧
      (∑ r : Fin n, α r (cycleSpanGraph n hn).eFY) = 1 := by
  constructor
  · intro ⟨hunb, hcons⟩
    have hparam : ∀ r s : Fin n, α r (cycleAtomicEdge n hn s) =
        (if s = r then (1 : ℝ) else 0) - α r (cycleSpanGraph n hn).eFY :=
      fun r => (cycle_unbiased_iff n hn r (α r)).mp (hunb r)
    have hsum := (isConservedLin_iff (cycleSpanGraph n hn) α).mp hcons (cycleSpanGraph n hn).eFY
    simp only [↓reduceIte] at hsum
    exact ⟨hparam, hsum⟩
  · intro ⟨hparam, hsum⟩
    refine ⟨fun r => (cycle_unbiased_iff n hn r (α r)).mpr (hparam r),
      (isConservedLin_iff (cycleSpanGraph n hn) α).mpr fun e => ?_⟩
    rcases cycleSpanGraph_edge_cases n hn e with rfl | ⟨s, rfl⟩
    · simpa using hsum
    · rw [if_neg (cycleAtomicEdge_ne_eFY n hn s)]
      simp_rw [hparam, Finset.sum_sub_distrib]
      have h1 : (∑ r : Fin n, if s = r then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [h1, hsum, sub_self]

/-- Exact row error formula on `C_{n+1}` with `eFY` weight `M` and uniform atomic weight `a`. -/
lemma cycle_weightedL1_eq (n : ℕ) (hn : 2 ≤ n) (M a : ℝ) (r : Fin n)
    (α : (cycleSpanGraph n hn).Edge → ℝ) (hunb : IsUnbiased (cycleSpanGraph n hn) r α) :
    weightedL1 (fun e => if e = (cycleSpanGraph n hn).eFY then M else a) α =
      (M + ((n : ℝ) - 1) * a) * |α (cycleSpanGraph n hn).eFY| +
        a * |1 - α (cycleSpanGraph n hn).eFY| := by
  set c := α (cycleSpanGraph n hn).eFY
  have hparam := (cycle_unbiased_iff n hn r α).mp hunb
  unfold weightedL1
  rw [sum_cycleSpanGraph_edges n hn]
  dsimp only
  simp only [↓reduceIte]
  have hsum_atom :
      (∑ s : Fin n,
        (if cycleAtomicEdge n hn s = (cycleSpanGraph n hn).eFY then M else a) *
          |α (cycleAtomicEdge n hn s)|) =
      a * |1 - c| + ((n : ℝ) - 1) * a * |c| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hr : (if cycleAtomicEdge n hn r = (cycleSpanGraph n hn).eFY then M else a) *
        |α (cycleAtomicEdge n hn r)| = a * |1 - c| := by
      rw [if_neg (cycleAtomicEdge_ne_eFY n hn r), hparam r, if_pos rfl]
    have hrest : (∑ s ∈ Finset.univ.erase r,
        (if cycleAtomicEdge n hn s = (cycleSpanGraph n hn).eFY then M else a) *
          |α (cycleAtomicEdge n hn s)|) = ((n : ℝ) - 1) * a * |c| := by
      have hterm : ∀ s ∈ Finset.univ.erase r,
          (if cycleAtomicEdge n hn s = (cycleSpanGraph n hn).eFY then M else a) *
            |α (cycleAtomicEdge n hn s)| = a * |c| := by
        intro s hs
        rw [if_neg (cycleAtomicEdge_ne_eFY n hn s), hparam s,
          if_neg (Finset.ne_of_mem_erase hs), zero_sub, abs_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
      ring
    rw [hr, hrest]
  rw [hsum_atom]
  ring

/-- Canonical spanning tree `T_0 = E(C_{n+1}) \ {e_0}` containing `eFY`. -/
def cycleTree (n : ℕ) (hn : 2 ≤ n) : Finset (cycleSpanGraph n hn).Edge :=
  Finset.univ.erase (cycleAtomicEdge n hn ⟨0, by omega⟩)

lemma cycleTree_isFYSpanningTree (n : ℕ) (hn : 2 ≤ n) :
    IsFYSpanningTree (cycleSpanGraph n hn) (cycleTree n hn) := by
  have hFY : (cycleSpanGraph n hn).eFY ∈ cycleTree n hn :=
    Finset.mem_erase.mpr ⟨(cycleAtomicEdge_ne_eFY n hn ⟨0, by omega⟩).symm, Finset.mem_univ _⟩
  have hcard_univ : Fintype.card (cycleSpanGraph n hn).Edge = n + 1 := by
    have h1 : (Finset.univ : Finset (cycleSpanGraph n hn).Edge).card = n + 1 := by
      have hcard_sum : (∑ _ : (cycleSpanGraph n hn).Edge, (1 : ℝ)) = (n : ℝ) + 1 := by
        rw [sum_cycleSpanGraph_edges n hn]
        simp; ring
      have hnat : ((Finset.univ : Finset (cycleSpanGraph n hn).Edge).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hcard_sum
      exact_mod_cast hnat
    exact h1
  have hcard : (cycleTree n hn).card = n := by
    unfold cycleTree
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_univ]
    omega
  -- Connectivity: vertex `n` reaches every `k ≥ 1` downward via atomic edges `n -> n-1 -> ... -> k`,
  -- and reaches `0` via `eFY`.
  have hconn : UndirConnected (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
      (fun e => e.1.2) (cycleTree n hn) := by
    have hdown : ∀ d : ℕ, (hd : d < n) →
        UndirReachable (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
          (fun e => e.1.2) (cycleTree n hn) (Fin.last n) ⟨n - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
        rw [hlast]
        exact undirReachable_refl _ _ _ _
      | succ k ih =>
        intro hk
        let s : Fin n := ⟨n - (k + 1), by omega⟩
        have hsne : s ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [s] at this; omega
        have hs_mem : cycleAtomicEdge n hn s ∈ cycleTree n hn :=
          Finset.mem_erase.mpr ⟨fun h => hsne (cycleAtomicEdge_injective n hn h), Finset.mem_univ _⟩
        have hstep : UndirReachable (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
            (fun e => e.1.2) (cycleTree n hn) ⟨n - k, by omega⟩ ⟨n - (k + 1), by omega⟩ := by
          have he := undirReachable_symm (undirReachable_edge
            (fun e : (cycleSpanGraph n hn).Edge => e.1.1) (fun e => e.1.2) hs_mem)
          have h1 : (cycleAtomicEdge n hn s).1.2 = (⟨n - k, by omega⟩ : Fin (n + 1)) := by
            ext; simp [cycleAtomicEdge, s]; omega
          have h2 : (cycleAtomicEdge n hn s).1.1 = (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) := by
            ext; simp [cycleAtomicEdge, s]
          rwa [h1, h2] at he
        exact undirReachable_trans (ih (by omega)) hstep
    have hnv : ∀ v : Fin (n + 1),
        UndirReachable (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
          (fun e => e.1.2) (cycleTree n hn) (Fin.last n) v := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0
        exact undirReachable_symm (undirReachable_edge _ _ hFY)
      · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv0 (Fin.ext h)
        have heq : (⟨n - (n - v.val), by omega⟩ : Fin (n + 1)) = v := by
          ext; dsimp; omega
        rw [← heq]
        exact hdown (n - v.val) (by omega)
    intro u v
    exact undirReachable_trans (undirReachable_symm (hnv u)) (hnv v)
  exact ⟨hFY, hconn, hcard⟩

lemma cycleTree_cost_le (n : ℕ) (hn : 2 ≤ n) (M a : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ a) :
    treeCost (cycleSpanGraph n hn) (fun e => if e = (cycleSpanGraph n hn).eFY then M else a)
      (by omega) (cycleTree n hn) ≤ M + ((n : ℝ) - 1) * a := by
  have hsum : (∑ e ∈ cycleTree n hn, if e = (cycleSpanGraph n hn).eFY then M else a) =
      M + ((n : ℝ) - 1) * a := by
    unfold cycleTree
    have htotal := sum_cycleSpanGraph_edges n hn (fun e => if e = (cycleSpanGraph n hn).eFY then M else a)
    have hadd := Finset.add_sum_erase Finset.univ
      (fun e : (cycleSpanGraph n hn).Edge => if e = (cycleSpanGraph n hn).eFY then M else a)
      (Finset.mem_univ (cycleAtomicEdge n hn ⟨0, by omega⟩))
    have h0 : (if cycleAtomicEdge n hn ⟨0, by omega⟩ = (cycleSpanGraph n hn).eFY then M else a) = a :=
      if_neg (cycleAtomicEdge_ne_eFY n hn ⟨0, by omega⟩)
    have hatom_sum : (∑ s : Fin n, if cycleAtomicEdge n hn s = (cycleSpanGraph n hn).eFY then M else a) =
        (n : ℝ) * a := by
      have ht : ∀ s : Fin n, (if cycleAtomicEdge n hn s = (cycleSpanGraph n hn).eFY then M else a) = a :=
        fun s => if_neg (cycleAtomicEdge_ne_eFY n hn s)
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [if_pos rfl, hatom_sum] at htotal
    linarith
  rw [← hsum]
  exact treeCost_le_sum_tree (by omega) (cycleSpanGraph n hn) _
    (fun e => by split_ifs <;> assumption) (cycleTree n hn)

/-! ### 2. Exact Optima on `C_{n+1}` and Theorem 5 -/

lemma cycle_optInt_optTree_eq (n : ℕ) (hn : 2 ≤ n) (M a : ℝ) (hM : 0 < M) (ha : 0 ≤ a) :
    optInt (cycleSpanGraph n hn) (fun e => if e = (cycleSpanGraph n hn).eFY then M else a) (by omega) =
      M + ((n : ℝ) - 1) * a ∧
    optTree (cycleSpanGraph n hn) (fun e => if e = (cycleSpanGraph n hn).eFY then M else a) (by omega) =
      M + ((n : ℝ) - 1) * a := by
  let ε : (cycleSpanGraph n hn).Edge → ℝ := fun e => if e = (cycleSpanGraph n hn).eFY then M else a
  have hεnn : ∀ e, 0 ≤ ε e := fun e => by dsimp [ε]; split_ifs <;> linarith
  have hconn := cycleSpanGraph_isConnected n hn
  have hT := cycleTree_isFYSpanningTree n hn
  have hTcost := cycleTree_cost_le n hn M a (le_of_lt hM) ha
  obtain ⟨_, _, _, hint_le_tree⟩ := opt_chain_nonneg hn (cycleSpanGraph n hn) hconn ε hεnn
  have htree_le : optTree (cycleSpanGraph n hn) ε (by omega) ≤ M + ((n : ℝ) - 1) * a := by
    have h1 : optTree (cycleSpanGraph n hn) ε (by omega) ≤
        treeCost (cycleSpanGraph n hn) ε (by omega) (cycleTree n hn) := by
      unfold optTree
      refine csInf_le ⟨0, fun c ⟨S, _, hc⟩ => hc ▸ ?_⟩ ⟨cycleTree n hn, hT, rfl⟩
      exact le_trans (Finset.sum_nonneg fun e _ => hεnn e)
        (Finset.le_sup' (fun r : Fin n => ∑ e ∈ treePathEdges (cycleSpanGraph n hn) S r.castSucc r.succ, ε e)
          (Finset.mem_univ ⟨0, by omega⟩))
    exact h1.trans hTcost
  have hlower : ∀ β : Fin n → (cycleSpanGraph n hn).Edge → ℤ,
      IsFeasibleInt (cycleSpanGraph n hn) β →
      M + ((n : ℝ) - 1) * a ≤ maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) := by
    intro β hβ
    have hsum := ((cycle_isFeasibleFrac_iff n hn (fun r e => (β r e : ℝ))).mp hβ).2
    have hex : ∃ r0 : Fin n, β r0 (cycleSpanGraph n hn).eFY ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (∑ r : Fin n, (β r (cycleSpanGraph n hn).eFY : ℝ)) = 0 := by
        simp [hall]
      linarith
    obtain ⟨r0, hr0⟩ := hex
    have habs_ge1 : (1 : ℝ) ≤ |(β r0 (cycleSpanGraph n hn).eFY : ℝ)| := by
      have hi : (1 : ℤ) ≤ |β r0 (cycleSpanGraph n hn).eFY| := Int.one_le_abs hr0
      exact_mod_cast hi
    have hrow := cycle_weightedL1_eq n hn M a r0 (fun e => (β r0 e : ℝ)) (hβ.1 r0)
    have hcoef_nn : 0 ≤ M + ((n : ℝ) - 1) * a := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      nlinarith
    have hterm_ge : M + ((n : ℝ) - 1) * a ≤ weightedL1 ε (fun e => (β r0 e : ℝ)) := by
      rw [hrow]
      have h1 : M + ((n : ℝ) - 1) * a ≤ (M + ((n : ℝ) - 1) * a) * |(β r0 (cycleSpanGraph n hn).eFY : ℝ)| :=
        le_mul_of_one_le_right hcoef_nn habs_ge1
      have h2 : 0 ≤ a * |1 - (β r0 (cycleSpanGraph n hn).eFY : ℝ)| :=
        mul_nonneg ha (abs_nonneg _)
      linarith
    exact hterm_ge.trans (Finset.le_sup'
      (fun r : Fin n => weightedL1 ε (fun e => (β r e : ℝ))) (Finset.mem_univ r0))
  have hne_int : ({c : ℝ | ∃ β : Fin n → (cycleSpanGraph n hn).Edge → ℤ,
      IsFeasibleInt (cycleSpanGraph n hn) β ∧
      maxRowErr (by omega) ε (fun r e => (β r e : ℝ)) = c}).Nonempty := by
    obtain ⟨hu, hc, _, hm⟩ := treeFlowEst_feasible (by omega) (cycleSpanGraph n hn) hT ε
    exact ⟨treeCost (cycleSpanGraph n hn) ε (by omega) (cycleTree n hn),
      treeFlowEst (cycleSpanGraph n hn) (cycleTree n hn),
      ⟨fun r => (isUnbiased_iff_isUnitFlow _ r _).mpr (hu r),
        (isConservedLin_iff _ _).mpr hc⟩, hm⟩
  have hint_ge : M + ((n : ℝ) - 1) * a ≤ optInt (cycleSpanGraph n hn) ε (by omega) := by
    unfold optInt
    exact le_csInf hne_int (fun c ⟨β, hβ, hc⟩ => hc ▸ hlower β hβ)
  exact ⟨le_antisymm (hint_le_tree.trans htree_le) hint_ge,
    le_antisymm htree_le (hint_ge.trans hint_le_tree)⟩

lemma cycleEqualSplit_feasible_and_err (n : ℕ) (hn : 2 ≤ n) (M a : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ a) :
    IsFeasibleFrac (cycleSpanGraph n hn) (cycleEqualSplit n hn) ∧
    maxRowErr (by omega) (fun e => if e = (cycleSpanGraph n hn).eFY then M else a)
      (cycleEqualSplit n hn) = (M + 2 * ((n : ℝ) - 1) * a) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfeas : IsFeasibleFrac (cycleSpanGraph n hn) (cycleEqualSplit n hn) := by
    rw [cycle_isFeasibleFrac_iff]
    refine ⟨fun r s => ?_, ?_⟩
    · unfold cycleEqualSplit
      rw [if_pos rfl, if_neg (cycleAtomicEdge_ne_eFY n hn s)]
      by_cases hsr : s = r
      · subst hsr; simp [cycleAtomicEdge]
      · have hne : (cycleAtomicEdge n hn s).1 ≠ (r.castSucc, r.succ) := by
          intro h
          have hv := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
          simp only [cycleAtomicEdge, Fin.val_castSucc] at hv
          exact hsr (Fin.ext hv)
        simp [hsr, hne]
    · simp only [cycleEqualSplit, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
  have hrow : ∀ r : Fin n,
      weightedL1 (fun e => if e = (cycleSpanGraph n hn).eFY then M else a)
        (cycleEqualSplit n hn r) = (M + 2 * ((n : ℝ) - 1) * a) / (n : ℝ) := by
    intro r
    rw [cycle_weightedL1_eq n hn M a r _ (hfeas.1 r)]
    have hfy : cycleEqualSplit n hn r (cycleSpanGraph n hn).eFY = (1 : ℝ) / (n : ℝ) := by
      simp [cycleEqualSplit]
    rw [hfy]
    have hpos1 : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hpos2 : (0 : ℝ) ≤ 1 - (1 : ℝ) / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      rw [sub_nonneg, div_le_one hn_pos]
      exact hn1
    rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
    field_simp
    ring
  refine ⟨hfeas, ?_⟩
  unfold maxRowErr
  simp_rw [hrow]
  exact Finset.sup'_const _ _

lemma cycle_optFrac_eq_and_unique (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 < M) :
    optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) =
      (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ∧
    (∀ α : Fin n → (cycleSpanGraph n hn).Edge → ℝ,
      IsFeasibleFrac (cycleSpanGraph n hn) α →
      maxRowErr (by omega) (cycleWeights n hn M) α = (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) →
      α = cycleEqualSplit n hn) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcw : cycleWeights n hn M = fun e => if e = (cycleSpanGraph n hn).eFY then M else 1 := rfl
  obtain ⟨heq_feas, heq_err⟩ := cycleEqualSplit_feasible_and_err n hn M 1 (le_of_lt hM) zero_le_one
  rw [← hcw] at heq_err
  simp only [mul_one] at heq_err
  -- Key global affine lower bound for any `c : ℝ`:
  -- `(M + n - 1) * |c| + |1 - c| ≥ (M + n - 2) * c + 1`, strict unless `0 ≤ c ≤ 1`.
  have haff : ∀ c : ℝ,
      (M + ((n : ℝ) - 2)) * c + 1 ≤ (M + ((n : ℝ) - 1)) * |c| + |1 - c| := by
    intro c
    by_cases h0 : 0 ≤ c
    · by_cases h1 : c ≤ 1
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
      · push Not at h1
        rw [abs_of_nonneg h0, abs_of_neg (by linarith)]; linarith
    · push Not at h0
      rw [abs_of_neg h0, abs_of_nonneg (by linarith)]; nlinarith
  have haff_strict : ∀ c : ℝ, (c < 0 ∨ 1 < c) →
      (M + ((n : ℝ) - 2)) * c + 1 < (M + ((n : ℝ) - 1)) * |c| + |1 - c| := by
    intro c hc
    rcases hc with h0 | h1
    · rw [abs_of_neg h0, abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
  have hlower : ∀ α : Fin n → (cycleSpanGraph n hn).Edge → ℝ,
      IsFeasibleFrac (cycleSpanGraph n hn) α →
      (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ≤ maxRowErr (by omega) (cycleWeights n hn M) α := by
    intro α hα
    have hsum_c := ((cycle_isFeasibleFrac_iff n hn α).mp hα).2
    rw [div_le_iff₀ hn_pos]
    have hsum_row :
        M + 2 * ((n : ℝ) - 1) ≤ ∑ r : Fin n, weightedL1 (cycleWeights n hn M) (α r) := by
      have h1 : (∑ r : Fin n, ((M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1)) ≤
          ∑ r : Fin n, weightedL1 (cycleWeights n hn M) (α r) := by
        apply Finset.sum_le_sum; intro r _
        have hr := cycle_weightedL1_eq n hn M 1 r (α r) (hα.1 r)
        simp only [mul_one] at hr
        rw [hcw, hr]
        simpa using haff (α r (cycleSpanGraph n hn).eFY)
      have h2 : (∑ r : Fin n, ((M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1)) =
          M + 2 * ((n : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c]
        simp
        ring
      linarith
    have hmax_sum : (∑ r : Fin n, weightedL1 (cycleWeights n hn M) (α r)) ≤
        maxRowErr (by omega) (cycleWeights n hn M) α * (n : ℝ) := by
      calc (∑ r : Fin n, weightedL1 (cycleWeights n hn M) (α r))
          ≤ ∑ _ : Fin n, maxRowErr (by omega) (cycleWeights n hn M) α :=
            Finset.sum_le_sum fun r _ =>
              Finset.le_sup' (fun s : Fin n => weightedL1 (cycleWeights n hn M) (α s))
                (Finset.mem_univ r)
        _ = maxRowErr (by omega) (cycleWeights n hn M) α * (n : ℝ) := by simp [mul_comm]
    linarith
  have hopt : optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) =
      (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
    unfold optFrac
    apply le_antisymm
    · exact csInf_le ⟨(M + 2 * ((n : ℝ) - 1)) / (n : ℝ),
        fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα⟩ ⟨cycleEqualSplit n hn, heq_feas, heq_err⟩
    · exact le_csInf ⟨(M + 2 * ((n : ℝ) - 1)) / (n : ℝ), cycleEqualSplit n hn, heq_feas, heq_err⟩
        (fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα)
  refine ⟨hopt, fun α hα hmax_eq => ?_⟩
  obtain ⟨hparam, hsum_c⟩ := (cycle_isFeasibleFrac_iff n hn α).mp hα
  -- Every coordinate must achieve exact equality in both `haff` and `weightedL1 ≤ maxRowErr`
  have hrow_le : ∀ r : Fin n,
      weightedL1 (cycleWeights n hn M) (α r) ≤ (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
    intro r
    rw [← hmax_eq]
    exact Finset.le_sup' (fun s : Fin n => weightedL1 (cycleWeights n hn M) (α s))
      (Finset.mem_univ r)
  have hsum_aff_eq :
      (∑ r : Fin n, ((M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1)) =
      ∑ _ : Fin n, (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    ring
  have hterm_le : ∀ r : Fin n,
      (M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1 ≤
        (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
    intro r
    have hr := cycle_weightedL1_eq n hn M 1 r (α r) (hα.1 r)
    simp only [mul_one] at hr
    have h1 := haff (α r (cycleSpanGraph n hn).eFY)
    have h2 := hrow_le r
    rw [hcw, hr] at h2
    linarith
  have hterm_eq : ∀ r : Fin n,
      (M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1 =
        (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
    intro r
    by_contra hne
    have hlt : (M + ((n : ℝ) - 2)) * α r (cycleSpanGraph n hn).eFY + 1 <
        (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := lt_of_le_of_ne (hterm_le r) hne
    have hsum_lt :
        (∑ s : Fin n, ((M + ((n : ℝ) - 2)) * α s (cycleSpanGraph n hn).eFY + 1)) <
        ∑ _ : Fin n, (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) :=
      Finset.sum_lt_sum (fun s _ => hterm_le s) ⟨r, Finset.mem_univ r, hlt⟩
    linarith
  have hc_eq : ∀ r : Fin n, α r (cycleSpanGraph n hn).eFY = (1 : ℝ) / (n : ℝ) := by
    intro r
    have he := hterm_eq r
    have hcoef_pos : 0 < M + ((n : ℝ) - 2) := by linarith
    have hdiff : (M + ((n : ℝ) - 2)) * (α r (cycleSpanGraph n hn).eFY - (1 : ℝ) / (n : ℝ)) = 0 := by
      have : (M + ((n : ℝ) - 2)) * ((1 : ℝ) / (n : ℝ)) + 1 = (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) := by
        field_simp; ring
      linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · linarith
    · linarith
  -- Avoid unused warning on `haff_strict`: it is not even needed once `hterm_eq` gives `c = 1/n` directly!
  have _ := haff_strict
  funext r e
  rcases cycleSpanGraph_edge_cases n hn e with rfl | ⟨s, rfl⟩
  · simp [cycleEqualSplit, hc_eq r]
  · rw [hparam r s, hc_eq r]
    unfold cycleEqualSplit
    rw [if_neg (cycleAtomicEdge_ne_eFY n hn s)]
    by_cases hsr : s = r
    · subst hsr; simp [cycleAtomicEdge]
    · have hne : (cycleAtomicEdge n hn s).1 ≠ (r.castSucc, r.succ) := by
        intro h
        have hv := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
        simp only [cycleAtomicEdge, Fin.val_castSucc] at hv
        exact hsr (Fin.ext hv)
      simp [hsr, hne]

lemma cycle_optFrac_zeroAtomic (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 < M) :
    optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) = M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcw : cycleZeroAtomicWeights n hn M = fun e => if e = (cycleSpanGraph n hn).eFY then M else 0 := rfl
  obtain ⟨heq_feas, heq_err⟩ := cycleEqualSplit_feasible_and_err n hn M 0 (le_of_lt hM) le_rfl
  rw [← hcw] at heq_err
  simp only [mul_zero, add_zero] at heq_err
  have hlower : ∀ α : Fin n → (cycleSpanGraph n hn).Edge → ℝ,
      IsFeasibleFrac (cycleSpanGraph n hn) α →
      M / (n : ℝ) ≤ maxRowErr (by omega) (cycleZeroAtomicWeights n hn M) α := by
    intro α hα
    have hsum_c := ((cycle_isFeasibleFrac_iff n hn α).mp hα).2
    rw [div_le_iff₀ hn_pos]
    have hsum_abs : (1 : ℝ) ≤ ∑ r : Fin n, |α r (cycleSpanGraph n hn).eFY| := by
      calc (1 : ℝ) = |∑ r : Fin n, α r (cycleSpanGraph n hn).eFY| := by rw [hsum_c, abs_one]
        _ ≤ ∑ r : Fin n, |α r (cycleSpanGraph n hn).eFY| := Finset.abs_sum_le_sum_abs _ _
    have hrow : ∀ r : Fin n,
        M * |α r (cycleSpanGraph n hn).eFY| ≤ maxRowErr (by omega) (cycleZeroAtomicWeights n hn M) α := by
      intro r
      have hr := cycle_weightedL1_eq n hn M 0 r (α r) (hα.1 r)
      simp only [mul_zero, add_zero, zero_mul] at hr
      rw [← hr, ← hcw]
      exact Finset.le_sup' (fun s : Fin n => weightedL1 (cycleZeroAtomicWeights n hn M) (α s))
        (Finset.mem_univ r)
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * ∑ r : Fin n, |α r (cycleSpanGraph n hn).eFY| :=
          mul_le_mul_of_nonneg_left hsum_abs (le_of_lt hM)
      _ = ∑ r : Fin n, M * |α r (cycleSpanGraph n hn).eFY| := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin n, maxRowErr (by omega) (cycleZeroAtomicWeights n hn M) α :=
          Finset.sum_le_sum fun r _ => hrow r
      _ = maxRowErr (by omega) (cycleZeroAtomicWeights n hn M) α * (n : ℝ) := by simp [mul_comm]
  unfold optFrac
  apply le_antisymm
  · exact csInf_le ⟨M / (n : ℝ), fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα⟩
      ⟨cycleEqualSplit n hn, heq_feas, heq_err⟩
  · exact le_csInf ⟨M / (n : ℝ), cycleEqualSplit n hn, heq_feas, heq_err⟩
      (fun c ⟨α, hα, hc⟩ => hc ▸ hlower α hα)

/-- Theorem 5 (Main Theorem B: Exact Sharpness of Integrality Gap `= n` on `C_{n+1}` &
Nonlinear Conserved Lower Bound). -/
theorem cycle_sharpness_and_nonlinear_conserved_bound
    (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 < M) :
    ((cycleSpanGraph n hn).IsConnected ∧
      optInt (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
        M + ((n : ℝ) - 1) ∧
      optTree (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
        M + ((n : ℝ) - 1)) ∧
    (optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
        (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ∧
      IsFeasibleFrac (cycleSpanGraph n hn) (cycleEqualSplit n hn) ∧
      maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (cycleWeights n hn M)
          (cycleEqualSplit n hn) =
        (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ∧
      (∀ α : Fin n → (cycleSpanGraph n hn).Edge → ℝ,
        IsFeasibleFrac (cycleSpanGraph n hn) α →
        maxRowErr (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) (cycleWeights n hn M) α =
          (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) →
        α = cycleEqualSplit n hn) ∧
      (∀ qHat : ((cycleSpanGraph n hn).Edge → ℝ) → Fin n → ℝ,
        (∀ y ∈ ConsistentObs (cycleSpanGraph n hn) (cycleWeights n hn M),
          (∑ r : Fin n, qHat y r) = y (cycleSpanGraph n hn).eFY) →
        ENNReal.ofReal ((M + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ≤
          Finset.univ.sup'
            ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
            (fun r : Fin n =>
              worstCaseErr (cycleSpanGraph n hn) (cycleWeights n hn M) r (fun y => qHat y r)))) ∧
    (sSup {R : ℝ | ∃ (G : SpanGraph n) (hG : G.IsConnected) (ε : G.Edge → ℝ)
        (hε : ∀ e, 0 < ε e),
        R = optInt G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
          optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)} = (n : ℝ) ∧
      sSup {R : ℝ | ∃ (G : SpanGraph n) (hG : G.IsConnected) (ε : G.Edge → ℝ)
        (hε : ∀ e, 0 < ε e),
        R = optTree G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
          optFrac G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)} = (n : ℝ) ∧
      optInt (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
        optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = (n : ℝ) ∧
      optTree (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
        optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hconn := cycleSpanGraph_isConnected n hn
  obtain ⟨hint1, htree1⟩ := cycle_optInt_optTree_eq n hn M 1 hM zero_le_one
  simp only [mul_one] at hint1 htree1
  obtain ⟨hfrac1, huniq1⟩ := cycle_optFrac_eq_and_unique n hn M hM
  obtain ⟨heq_feas, heq_err⟩ := cycleEqualSplit_feasible_and_err n hn M 1 (le_of_lt hM) zero_le_one
  simp only [mul_one] at heq_err
  -- Nonlinear conserved lower bound via single consistent `y*` and `n` feasible flows `q^(r)`
  have hnonlin : ∀ qHat : ((cycleSpanGraph n hn).Edge → ℝ) → Fin n → ℝ,
      (∀ y ∈ ConsistentObs (cycleSpanGraph n hn) (cycleWeights n hn M),
        (∑ r : Fin n, qHat y r) = y (cycleSpanGraph n hn).eFY) →
      ENNReal.ofReal ((M + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ≤
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun r : Fin n =>
            worstCaseErr (cycleSpanGraph n hn) (cycleWeights n hn M) r (fun y => qHat y r)) := by
    intro qHat hcons
    let ystar : (cycleSpanGraph n hn).Edge → ℝ :=
      fun e => if e = (cycleSpanGraph n hn).eFY then M + ((n : ℝ) - 2) else 0
    let qr : Fin n → Fin n → ℝ := fun r s => if s = r then -1 else 1
    have hqr_feas : ∀ r : Fin n,
        qr r ∈ FeasibleFlowPolytope (cycleSpanGraph n hn) (cycleWeights n hn M) ystar := by
      intro r e
      rcases cycleSpanGraph_edge_cases n hn e with rfl | ⟨s, rfl⟩
      · have hspan : spanVal (qr r) (cycleSpanGraph n hn).eFY.1 = (n : ℝ) - 2 := by
          rw [spanVal, SpanGraph.eFY, cumPotential_zero, sub_zero]
          simp only [cumPotential, Fin.val_last, Fin.is_lt, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hr : qr r r = -1 := by simp [qr]
          have hrest : (∑ s ∈ Finset.univ.erase r, qr r s) = (n : ℝ) - 1 := by
            have ht : ∀ s ∈ Finset.univ.erase r, qr r s = 1 :=
              fun s hs => by simp [qr, Finset.ne_of_mem_erase hs]
            rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          linarith
        rw [hspan]
        simp only [ystar, cycleWeights, ↓reduceIte]
        have hsub : ((n : ℝ) - 2) - (M + ((n : ℝ) - 2)) = -M := by ring
        rw [hsub, abs_neg, abs_of_pos hM]
      · have hspan : spanVal (qr r) (cycleAtomicEdge n hn s).1 = qr r s :=
          cumPotential_succ (qr r) s
        rw [hspan]
        simp only [ystar, cycleWeights, cycleAtomicEdge_ne_eFY n hn s, ↓reduceIte, sub_zero]
        dsimp [qr]
        split_ifs <;> norm_num
    have hystar_cons : ystar ∈ ConsistentObs (cycleSpanGraph n hn) (cycleWeights n hn M) :=
      ⟨qr ⟨0, by omega⟩, hqr_feas ⟨0, by omega⟩⟩
    have hsum_qhat : (∑ r : Fin n, qHat ystar r) = M + ((n : ℝ) - 2) := by
      simpa [ystar] using hcons ystar hystar_cons
    have hsum_diff : (∑ r : Fin n, (qHat ystar r - qr r r)) = M + 2 * ((n : ℝ) - 1) := by
      have hqr_diag : (∑ r : Fin n, qr r r) = -(n : ℝ) := by
        simp [qr]
      rw [Finset.sum_sub_distrib, hsum_qhat, hqr_diag]
      ring
    have hex_r : ∃ r0 : Fin n, (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) ≤ |qHat ystar r0 - qr r0 r0| := by
      by_contra hall
      push Not at hall
      have hlt : (∑ r : Fin n, (qHat ystar r - qr r r)) <
          ∑ _ : Fin n, (M + 2 * ((n : ℝ) - 1)) / (n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun r _ => (le_abs_self _).trans_lt (hall r))
      have hrhs : (∑ _ : Fin n, (M + 2 * ((n : ℝ) - 1)) / (n : ℝ)) = M + 2 * ((n : ℝ) - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      linarith
    obtain ⟨r0, hr0⟩ := hex_r
    have hw : ENNReal.ofReal ((M + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ≤
        worstCaseErr (cycleSpanGraph n hn) (cycleWeights n hn M) r0 (fun y => qHat y r0) := by
      unfold worstCaseErr
      exact (ENNReal.ofReal_le_ofReal hr0).trans
        (le_iSup₂_of_le ystar hystar_cons (le_iSup₂_of_le (qr r0) (hqr_feas r0) le_rfl))
    exact hw.trans (Finset.le_sup'
      (fun r : Fin n =>
        worstCaseErr (cycleSpanGraph n hn) (cycleWeights n hn M) r (fun y => qHat y r))
      (Finset.mem_univ r0))
  -- Zero-atomic attainment `= n`
  obtain ⟨hint0, htree0⟩ := cycle_optInt_optTree_eq n hn M 0 hM le_rfl
  simp only [mul_zero, add_zero] at hint0 htree0
  have hint0' : optInt (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) = M := hint0
  have htree0' : optTree (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) = M := htree0
  have hfrac0 := cycle_optFrac_zeroAtomic n hn M hM
  have hratio_int0 :
      optInt (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) /
        optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) = (n : ℝ) := by
    rw [hint0', hfrac0]; field_simp
  have hratio_tree0 :
      optTree (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) /
        optFrac (cycleSpanGraph n hn) (cycleZeroAtomicWeights n hn M) (by omega) = (n : ℝ) := by
    rw [htree0', hfrac0]; field_simp
  -- Universal upper bound `< n` and exact `sSup = n` for both `optInt / optFrac` and `optTree / optFrac`
  let S_int : Set ℝ :=
    {R : ℝ | ∃ (G : SpanGraph n) (_ : G.IsConnected) (ε : G.Edge → ℝ) (_ : ∀ e, 0 < ε e),
      R = optInt G ε (by omega) / optFrac G ε (by omega)}
  let S_tree : Set ℝ :=
    {R : ℝ | ∃ (G : SpanGraph n) (_ : G.IsConnected) (ε : G.Edge → ℝ) (_ : ∀ e, 0 < ε e),
      R = optTree G ε (by omega) / optFrac G ε (by omega)}
  have hupper_both : ∀ (G : SpanGraph n) (_ : G.IsConnected) (ε : G.Edge → ℝ) (_ : ∀ e, 0 < ε e),
      optInt G ε (by omega) / optFrac G ε (by omega) ≤ (n : ℝ) ∧
      optTree G ε (by omega) / optFrac G ε (by omega) ≤ (n : ℝ) := by
    intro G hGc ε hε
    have hT3 := universal_lower_bounds_and_conserved_optima_existence n hn G hGc ε (fun e => le_of_lt (hε e))
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hfor0 : numComps (contractedSrc G (by omega)) (contractedDst G (by omega)) ∅ +
        (∅ : Finset G.NonFYEdge).card = Fintype.card (Fin n) := by
      simp [numComps_empty]
    obtain ⟨T0, _, _, hT0_conn, hT0_card⟩ := exists_spanningTree_between
      (contractedSrc G (by omega)) (contractedDst G (by omega)) (Finset.empty_subset Finset.univ) hfor0
      (contracted_connected (by omega) G hGc)
    rw [Fintype.card_fin] at hT0_card
    have hT0 : IsContractedSpanningTree G (by omega) T0 := ⟨hT0_conn, hT0_card⟩
    have hfin : ({T' : Finset G.NonFYEdge | IsContractedSpanningTree G (by omega) T'}).Finite := Set.toFinite _
    obtain ⟨T', hT'm, hT'min⟩ := Finset.exists_min_image hfin.toFinset
      (fun T => ∑ e ∈ T, ε e.1) ⟨T0, hfin.mem_toFinset.mpr hT0⟩
    have hMST : IsContractedMST G ε (by omega) T' :=
      ⟨hfin.mem_toFinset.mp hT'm, fun S hS => hT'min S (hfin.mem_toFinset.mpr hS)⟩
    have hT4 := (contracted_mst_upper_bound_and_separation n hn G hGc ε
      (fun e => le_of_lt (hε e)) T' hMST).2.2.1 hε
    have hfrac_pos : 0 < optFrac G ε (by omega) := by
      have hlb := hT3.2.2
      have hfy_pos : 0 < ε G.eFY / (n : ℝ) := div_pos (hε G.eFY) hn_pos
      have hcd_nn : 0 ≤ ∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) := by
        apply Finset.sum_nonneg; intro r _
        exact le_of_lt (hT3.2.1 (fun _ => 0) |> fun _ =>
          undirDistOn_pos (contractedSrc G (by omega)) (contractedDst G (by omega))
            (fun e => ε e.1) (fun e => hε e.1) Finset.univ
            (contracted_connected (by omega) G hGc _ _) (contractMap_adj_ne hn r))
      have h2 : ε G.eFY / (n : ℝ) ≤ (ε G.eFY + ∑ r : Fin n, contractedDist G ε (by omega)
          (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      exact hfy_pos.trans_le (h2.trans ((le_max_right _ _).trans hlb))
    have htree_div : optTree G ε (by omega) / optFrac G ε (by omega) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hfrac_pos]; linarith [hT4.2.2.2]
    have hint_div : optInt G ε (by omega) / optFrac G ε (by omega) ≤
        optTree G ε (by omega) / optFrac G ε (by omega) :=
      div_le_div_of_nonneg_right hT4.2.2.1 (le_of_lt hfrac_pos)
    exact ⟨hint_div.trans htree_div, htree_div⟩
  have hcycle_mem : ∀ M' : ℝ, 0 < M' →
      (M' + ((n : ℝ) - 1)) / ((M' + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ∈ S_int ∧
      (M' + ((n : ℝ) - 1)) / ((M' + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ∈ S_tree := by
    intro M' hM'
    have hε' : ∀ e, 0 < cycleWeights n hn M' e := fun e => by
      unfold cycleWeights; split_ifs <;> linarith
    obtain ⟨hi', ht'⟩ := cycle_optInt_optTree_eq n hn M' 1 hM' zero_le_one
    simp only [mul_one] at hi' ht'
    have hi'' : optInt (cycleSpanGraph n hn) (cycleWeights n hn M') (by omega) = M' + ((n : ℝ) - 1) := hi'
    have ht'' : optTree (cycleSpanGraph n hn) (cycleWeights n hn M') (by omega) = M' + ((n : ℝ) - 1) := ht'
    obtain ⟨hf', _⟩ := cycle_optFrac_eq_and_unique n hn M' hM'
    exact ⟨⟨cycleSpanGraph n hn, hconn, cycleWeights n hn M', hε', by rw [hi'', hf']⟩,
      ⟨cycleSpanGraph n hn, hconn, cycleWeights n hn M', hε', by rw [ht'', hf']⟩⟩
  have hsSup_eq : ∀ S : Set ℝ,
      (∀ R ∈ S, R ≤ (n : ℝ)) →
      (∀ M' : ℝ, 0 < M' → (M' + ((n : ℝ) - 1)) / ((M' + 2 * ((n : ℝ) - 1)) / (n : ℝ)) ∈ S) →
      sSup S = (n : ℝ) := by
    intro S hle hmem
    have hne : S.Nonempty := ⟨_, hmem 1 zero_lt_one⟩
    have hbdd : BddAbove S := ⟨(n : ℝ), hle⟩
    apply le_antisymm
    · exact csSup_le hne hle
    · by_contra hlt
      push Not at hlt
      set η : ℝ := (n : ℝ) - sSup S
      have hη : 0 < η := by linarith
      let M' : ℝ := (n : ℝ) * ((n : ℝ) - 1) / η + 1
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hM' : 0 < M' := by positivity
      have hR := le_csSup hbdd (hmem M' hM')
      have hden_pos : 0 < M' + 2 * ((n : ℝ) - 1) := by linarith
      have hgap : (n : ℝ) - (M' + ((n : ℝ) - 1)) / ((M' + 2 * ((n : ℝ) - 1)) / (n : ℝ)) < η := by
        have hrew : (n : ℝ) - (M' + ((n : ℝ) - 1)) / ((M' + 2 * ((n : ℝ) - 1)) / (n : ℝ)) =
            (n : ℝ) * ((n : ℝ) - 1) / (M' + 2 * ((n : ℝ) - 1)) := by
          field_simp; ring
        rw [hrew, div_lt_iff₀ hden_pos]
        have hM'mul : (n : ℝ) * ((n : ℝ) - 1) < M' * η := by
          have : M' * η = (n : ℝ) * ((n : ℝ) - 1) + η := by
            dsimp [M']; field_simp
          linarith
        nlinarith
      linarith
  have hsSup_int : sSup S_int = (n : ℝ) :=
    hsSup_eq S_int (fun _ ⟨G, hGc, ε, hε, hR⟩ => hR ▸ (hupper_both G hGc ε hε).1)
      (fun M' hM' => (hcycle_mem M' hM').1)
  have hsSup_tree : sSup S_tree = (n : ℝ) :=
    hsSup_eq S_tree (fun _ ⟨G, hGc, ε, hε, hR⟩ => hR ▸ (hupper_both G hGc ε hε).2)
      (fun M' hM' => (hcycle_mem M' hM').2)
  exact ⟨⟨hconn, hint1, htree1⟩,
    ⟨hfrac1, heq_feas, heq_err, huniq1, hnonlin⟩,
    ⟨hsSup_int, hsSup_tree, hratio_int0, hratio_tree0⟩⟩

/-! ### 3. Price of Full-Year Conservation Dichotomy (Theorem 6) -/

/-- On `C_{n+1}` with unit atomic weights and any `M > 0`, `OPT_free = 1`. -/
lemma cycle_optFree_eq_one (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 < M) :
    optFree (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) = 1 := by
  have hconn := cycleSpanGraph_isConnected n hn
  have hεnn : ∀ e, 0 ≤ cycleWeights n hn M e := fun e => by
    unfold cycleWeights; split_ifs <;> linarith
  have hdist_one : ∀ r : Fin n,
      undirDist (cycleSpanGraph n hn) (cycleWeights n hn M) r.castSucc r.succ = 1 := by
    intro r
    have hle : undirDist (cycleSpanGraph n hn) (cycleWeights n hn M) r.castSucc r.succ ≤ 1 := by
      have : Fintype (Finset.univ : Finset (cycleSpanGraph n hn).Edge) :=
        Finset.fintypeCoeSort Finset.univ
      let p : DirWalk
          (undirArcSrc (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
            (fun e => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
            (fun e => e.1.1.2)) r.castSucc r.succ :=
        .cons (⟨cycleAtomicEdge n hn r, Finset.mem_univ _⟩, true) rfl rfl (.nil r.succ)
      have hno := undir_noNegCycle (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
        (fun e => e.1.2) (cycleWeights n hn M) hεnn Finset.univ
      have h1 := (dirDist_attained _ _ _ hno (hconn r.castSucc r.succ)).2 p
      have hw : p.weight (fun a => cycleWeights n hn M a.1.1) = 1 := by
        simp [p, DirWalk.weight, cycleWeights, cycleAtomicEdge_ne_eFY n hn r]
      unfold undirDist undirDistOn; linarith
    have hge : 1 ≤ undirDist (cycleSpanGraph n hn) (cycleWeights n hn M) r.castSucc r.succ := by
      have : Fintype (Finset.univ : Finset (cycleSpanGraph n hn).Edge) :=
        Finset.fintypeCoeSort Finset.univ
      have hno := undir_noNegCycle (fun e : (cycleSpanGraph n hn).Edge => e.1.1)
        (fun e => e.1.2) (cycleWeights n hn M) hεnn Finset.univ
      obtain ⟨p, _, hpw⟩ := (dirDist_attained _ _ _ hno (hconn r.castSucc r.succ)).1
      unfold undirDist undirDistOn
      rw [← hpw]
      -- Any walk from `r.castSucc` to `r.succ` in `C_{n+1}` (`n ≥ 2`) must traverse at least one
      -- atomic edge, since `eFY = (0, n)` only connects `0` and `n` (whose distance is `n ≥ 2`).
      have hex_atom : ∀ {u v : Fin (n + 1)}
          (q : DirWalk
            (undirArcSrc (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
              (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
              (fun e => e.1.1.2)) u v),
          (∀ a ∈ q.arcs, a.1.1 = (cycleSpanGraph n hn).eFY) →
          u = v ∨ (u ∈ ({0, Fin.last n} : Set (Fin (n + 1))) ∧
            v ∈ ({0, Fin.last n} : Set (Fin (n + 1)))) := by
        intro u v q hq
        induction q with
        | nil x => exact Or.inl rfl
        | @cons x y z a hs hd rest ih =>
          have ha := hq a List.mem_cons_self
          have hxy : x ∈ ({0, Fin.last n} : Set (Fin (n + 1))) ∧
              y ∈ ({0, Fin.last n} : Set (Fin (n + 1))) := by
            rcases a with ⟨⟨e, _⟩, b⟩
            dsimp only at ha
            subst ha
            cases b <;> simp only [undirArcSrc, undirArcDst, SpanGraph.eFY] at hs hd
            · rw [← hs, ← hd]; simp
            · rw [← hs, ← hd]; simp
          rcases ih (fun c hc => hq c (List.mem_cons_of_mem _ hc)) with rfl | ⟨_, hz⟩
          · exact Or.inr hxy
          · exact Or.inr ⟨hxy.1, hz⟩
      have hnot_all_FY : ¬ ∀ a ∈ p.arcs, a.1.1 = (cycleSpanGraph n hn).eFY := by
        intro hall
        rcases hex_atom p hall with heq | ⟨h1, h2⟩
        · have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_castSucc,
            Fin.val_succ, Fin.val_zero, Fin.val_last] at h1 h2
          omega
      push Not at hnot_all_FY
      obtain ⟨a0, ha0_mem, ha0_ne⟩ := hnot_all_FY
      -- Walk weight is `≥` the weight of any single arc `a0` in `p.arcs`
      have harc_le : ∀ {u v : Fin (n + 1)}
          (q : DirWalk
            (undirArcSrc (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
              (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) => e.1.1.1)
              (fun e => e.1.1.2)) u v)
          (c : ↥(Finset.univ : Finset (cycleSpanGraph n hn).Edge) × Bool),
          c ∈ q.arcs → cycleWeights n hn M c.1.1 ≤ q.weight (fun a => cycleWeights n hn M a.1.1) := by
        intro u v q c hc
        induction q with
        | nil _ => cases hc
        | cons a _ _ rest ih =>
          simp only [DirWalk.arcs, List.mem_cons] at hc
          simp only [DirWalk.weight]
          have hnn_a : 0 ≤ cycleWeights n hn M a.1.1 := hεnn a.1.1
          have hnn_r : 0 ≤ rest.weight (fun x => cycleWeights n hn M x.1.1) :=
            undirWalk_weight_nonneg (fun e : (Finset.univ : Finset (cycleSpanGraph n hn).Edge) =>
              cycleWeights n hn M e.1) (fun e => hεnn e.1) rest
          rcases hc with rfl | htail
          · linarith
          · linarith [ih htail]
      have h1 : cycleWeights n hn M a0.1.1 = 1 := by
        unfold cycleWeights; rw [if_neg ha0_ne]
      linarith [harc_le p a0 ha0_mem]
    exact le_antisymm hle hge
  have hεpos : ∀ e, 0 < cycleWeights n hn M e := fun e => by
    unfold cycleWeights; split_ifs <;> linarith
  have hT1 := (unbiased_flow_correspondence_and_unconstrained_minimax n (by omega)
    (cycleSpanGraph n hn) hconn (cycleWeights n hn M) hεpos ⟨0, by omega⟩).2.2.2.2.2.1
  rw [hT1]
  simp_rw [hdist_one]
  exact Finset.sup'_const _ _

private def liftNoFYWalk {n : ℕ} {G : SpanGraph n} {u v : Fin (n + 1)}
    (w : DirWalk
      (undirArcSrc (fun e : (Finset.univ.erase G.eFY : Finset G.Edge) => e.1.1.1)
        (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ.erase G.eFY : Finset G.Edge) => e.1.1.1)
        (fun e => e.1.1.2)) u v) :
    DirWalk
      (undirArcSrc (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (Finset.univ : Finset G.Edge) => e.1.1.1) (fun e => e.1.1.2)) u v :=
  w.mapArcs (fun a => (⟨a.1.1, Finset.mem_univ _⟩, a.2))
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)

/-- Theorem 6 (Exact Price of Full-Year Conservation Dichotomy). -/
theorem price_of_conservation_dichotomy
    (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected)
    (ε₀ : G.NonFYEdge → ℝ) (hε₀ : ∀ e : G.NonFYEdge, 0 < ε₀ e) :
    ((G.IsConnectedWithoutFY →
        (∀ M : ℝ, 0 < M →
          optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
            Finset.univ.sup'
              ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, Finset.mem_univ _⟩
              (fun r : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) r.castSucc r.succ) ∧
          M / (n : ℝ) ≤
            optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        Tendsto (fun M : ℝ =>
          optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
            optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          atTop atTop) ∧
      (¬ G.IsConnectedWithoutFY →
        (∀ M : ℝ, 0 < M →
          M ≤ optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) ∧
        (∀ T : Finset G.Edge, IsFYSpanningTree G T → ∀ M : ℝ, 0 < M →
          optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
            optTree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ∧
          optTree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) ≤
            M + ∑ e ∈ T.erase G.eFY, withFYWeight G ε₀ 1 e) ∧
        Tendsto (fun M : ℝ =>
          optFrac G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
            optFree G (withFYWeight G ε₀ M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
          atTop (nhds 1))) ∧
    ((∀ M : ℝ, 0 < M →
        optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) = 1 ∧
        optFrac (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
          optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) =
          M / (n : ℝ) + 2 - 2 / (n : ℝ)) ∧
      optFrac (cycleSpanGraph 4 (Nat.le_add_left 2 2))
          (cycleWeights 4 (Nat.le_add_left 2 2) 1000) (Nat.zero_lt_succ 3) /
        optFree (cycleSpanGraph 4 (Nat.le_add_left 2 2))
          (cycleWeights 4 (Nat.le_add_left 2 2) 1000) (Nat.zero_lt_succ 3) =
        503 / 2 ∧
      Tendsto (fun M : ℝ =>
        optFrac (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) /
          optFree (cycleSpanGraph n hn) (cycleWeights n hn M)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 2 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hεM_pos : ∀ M : ℝ, 0 < M → ∀ e : G.Edge, 0 < withFYWeight G ε₀ M e := by
    intro M hM e
    unfold withFYWeight
    split_ifs with h
    · exact hM
    · exact hε₀ ⟨e, h⟩
  -- Part 1a: non-bridge case
  have hnonbridge : G.IsConnectedWithoutFY →
      (∀ M : ℝ, 0 < M →
        optFree G (withFYWeight G ε₀ M) (by omega) ≤
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun r : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) r.castSucc r.succ) ∧
        M / (n : ℝ) ≤ optFrac G (withFYWeight G ε₀ M) (by omega)) ∧
      Tendsto (fun M : ℝ =>
        optFrac G (withFYWeight G ε₀ M) (by omega) /
          optFree G (withFYWeight G ε₀ M) (by omega)) atTop atTop := by
    intro hnb
    set Cfree : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun r : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) r.castSucc r.succ)
    have hbounds : ∀ M : ℝ, 0 < M →
        optFree G (withFYWeight G ε₀ M) (by omega) ≤ Cfree ∧
        M / (n : ℝ) ≤ optFrac G (withFYWeight G ε₀ M) (by omega) := by
      intro M hM
      have hεp := hεM_pos M hM
      have hεnn : ∀ e, 0 ≤ withFYWeight G ε₀ M e := fun e => le_of_lt (hεp e)
      have hfree_eq := (unbiased_flow_correspondence_and_unconstrained_minimax n (by omega) G hconn
        (withFYWeight G ε₀ M) hεp ⟨0, by omega⟩).2.2.2.2.2.1
      have hfree_le : optFree G (withFYWeight G ε₀ M) (by omega) ≤ Cfree := by
        rw [hfree_eq]
        refine Finset.sup'_le _ _ fun r _ => ?_
        have hdist_le : undirDist G (withFYWeight G ε₀ M) r.castSucc r.succ ≤
            undirDistWithoutFY G (withFYWeight G ε₀ 1) r.castSucc r.succ := by
          have : Fintype (Finset.univ.erase G.eFY : Finset G.Edge) := Finset.fintypeCoeSort _
          have : Fintype (Finset.univ : Finset G.Edge) := Finset.fintypeCoeSort _
          have hno1 := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2)
            (withFYWeight G ε₀ 1) (fun e => le_of_lt (hεM_pos 1 zero_lt_one e))
            (Finset.univ.erase G.eFY)
          have hnoM := undir_noNegCycle (fun e : G.Edge => e.1.1) (fun e => e.1.2)
            (withFYWeight G ε₀ M) hεnn Finset.univ
          obtain ⟨q, _, hqw⟩ := (dirDist_attained _ _ _ hno1 (hnb r.castSucc r.succ)).1
          let qlift := liftNoFYWalk q
          have hleM := (dirDist_attained _ _ _ hnoM (hconn r.castSucc r.succ)).2 qlift
          have hweq : qlift.weight (fun a => withFYWeight G ε₀ M a.1.1) =
              q.weight (fun a => withFYWeight G ε₀ 1 a.1.1) := by
            dsimp only [qlift, liftNoFYWalk]
            rw [DirWalk.weight_mapArcs]
            have hcongr : ∀ {u v : Fin (n + 1)}
                (w : DirWalk
                  (undirArcSrc (fun e : (Finset.univ.erase G.eFY : Finset G.Edge) => e.1.1.1)
                    (fun e => e.1.1.2))
                  (undirArcDst (fun e : (Finset.univ.erase G.eFY : Finset G.Edge) => e.1.1.1)
                    (fun e => e.1.1.2)) u v),
                w.weight (fun a => withFYWeight G ε₀ M a.1.1) =
                  w.weight (fun a => withFYWeight G ε₀ 1 a.1.1) := by
              intro u v w
              induction w with
              | nil _ => rfl
              | cons a _ _ rest ih =>
                have hne : a.1.1 ≠ G.eFY := (Finset.mem_erase.mp a.1.2).1
                simp only [DirWalk.weight, ih]
                congr 1
                simp [withFYWeight, hne]
            exact hcongr q
          unfold undirDist undirDistWithoutFY undirDistOn; linarith
        exact hdist_le.trans (Finset.le_sup'
          (fun s : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) s.castSucc s.succ)
          (Finset.mem_univ r))
      have hfrac_ge : M / (n : ℝ) ≤ optFrac G (withFYWeight G ε₀ M) (by omega) := by
        have hT3 := (universal_lower_bounds_and_conserved_optima_existence n hn G hconn
          (withFYWeight G ε₀ M) hεnn).2.2
        have hfy : withFYWeight G ε₀ M G.eFY = M := by simp [withFYWeight]
        have hcd_nn : 0 ≤ ∑ r : Fin n, contractedDist G (withFYWeight G ε₀ M) (by omega)
            (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ) := by
          apply Finset.sum_nonneg; intro r _
          exact le_of_lt (undirDistOn_pos (contractedSrc G (by omega)) (contractedDst G (by omega))
            (fun e => withFYWeight G ε₀ M e.1) (fun e => hεp e.1) Finset.univ
            (contracted_connected (by omega) G hconn _ _) (contractMap_adj_ne hn r))
        have h1 : M / (n : ℝ) ≤ (withFYWeight G ε₀ M G.eFY +
            ∑ r : Fin n, contractedDist G (withFYWeight G ε₀ M) (by omega)
              (contractMap (by omega) r.castSucc) (contractMap (by omega) r.succ)) / (n : ℝ) := by
          rw [hfy]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
        exact h1.trans ((le_max_right _ _).trans hT3)
      exact ⟨hfree_le, hfrac_ge⟩
    have hCfree_pos : 0 < Cfree := by
      have hr0 : (⟨0, by omega⟩ : Fin n).castSucc ≠ (⟨0, by omega⟩ : Fin n).succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hpos0 : 0 < undirDistWithoutFY G (withFYWeight G ε₀ 1)
          (⟨0, by omega⟩ : Fin n).castSucc (⟨0, by omega⟩ : Fin n).succ :=
        undirDistOn_pos (fun e : G.Edge => e.1.1) (fun e => e.1.2)
          (withFYWeight G ε₀ 1) (hεM_pos 1 zero_lt_one) (Finset.univ.erase G.eFY) (hnb _ _) hr0
      exact hpos0.trans_le (Finset.le_sup'
        (fun s : Fin n => undirDistWithoutFY G (withFYWeight G ε₀ 1) s.castSucc s.succ)
        (Finset.mem_univ ⟨0, by omega⟩))
    have htend : Tendsto (fun M : ℝ =>
        optFrac G (withFYWeight G ε₀ M) (by omega) /
          optFree G (withFYWeight G ε₀ M) (by omega)) atTop atTop := by
      have hlin : Tendsto (fun M : ℝ => M / ((n : ℝ) * Cfree)) atTop atTop :=
        tendsto_id.atTop_div_const (mul_pos hn_pos hCfree_pos)
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      obtain ⟨hfree_le, hfrac_ge⟩ := hbounds M hM
      have hfree_pos : 0 < optFree G (withFYWeight G ε₀ M) (by omega) := by
        have hεp := hεM_pos M hM
        have hfree_eq := (unbiased_flow_correspondence_and_unconstrained_minimax n (by omega) G hconn
          (withFYWeight G ε₀ M) hεp ⟨0, by omega⟩).2.2.2.2.2.1
        rw [hfree_eq]
        have hr0 : (⟨0, by omega⟩ : Fin n).castSucc ≠ (⟨0, by omega⟩ : Fin n).succ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hpos0 : 0 < undirDist G (withFYWeight G ε₀ M)
            (⟨0, by omega⟩ : Fin n).castSucc (⟨0, by omega⟩ : Fin n).succ :=
          undirDistOn_pos (fun e : G.Edge => e.1.1) (fun e => e.1.2)
            (withFYWeight G ε₀ M) hεp Finset.univ (hconn _ _) hr0
        exact hpos0.trans_le (Finset.le_sup'
          (fun s : Fin n => undirDist G (withFYWeight G ε₀ M) s.castSucc s.succ)
          (Finset.mem_univ ⟨0, by omega⟩))
      calc M / ((n : ℝ) * Cfree) = (M / (n : ℝ)) / Cfree := by ring
        _ ≤ optFrac G (withFYWeight G ε₀ M) (by omega) / Cfree :=
            div_le_div_of_nonneg_right hfrac_ge (le_of_lt hCfree_pos)
        _ ≤ optFrac G (withFYWeight G ε₀ M) (by omega) /
              optFree G (withFYWeight G ε₀ M) (by omega) :=
            div_le_div_of_nonneg_left (le_trans (div_nonneg (le_of_lt hM) (le_of_lt hn_pos)) hfrac_ge)
              hfree_pos hfree_le
    exact ⟨hbounds, htend⟩
  -- Part 1b: bridge case
  have hbridge : ¬ G.IsConnectedWithoutFY →
      (∀ M : ℝ, 0 < M → M ≤ optFree G (withFYWeight G ε₀ M) (by omega)) ∧
      (∀ T : Finset G.Edge, IsFYSpanningTree G T → ∀ M : ℝ, 0 < M →
        optFrac G (withFYWeight G ε₀ M) (by omega) ≤
          optTree G (withFYWeight G ε₀ M) (by omega) ∧
        optTree G (withFYWeight G ε₀ M) (by omega) ≤
          M + ∑ e ∈ T.erase G.eFY, withFYWeight G ε₀ 1 e) ∧
      Tendsto (fun M : ℝ =>
        optFrac G (withFYWeight G ε₀ M) (by omega) /
          optFree G (withFYWeight G ε₀ M) (by omega)) atTop (nhds 1) := by
    intro hbr
    have hfree_ge : ∀ M : ℝ, 0 < M → M ≤ optFree G (withFYWeight G ε₀ M) (by omega) := by
      intro M hM
      have hgt := (bridge_optFree_gt hn G hconn (withFYWeight G ε₀ M) (hεM_pos M hM) hbr).2
      have hfy : withFYWeight G ε₀ M G.eFY = M := by simp [withFYWeight]
      linarith
    have htree_bound : ∀ T : Finset G.Edge, IsFYSpanningTree G T → ∀ M : ℝ, 0 < M →
        optFrac G (withFYWeight G ε₀ M) (by omega) ≤
          optTree G (withFYWeight G ε₀ M) (by omega) ∧
        optTree G (withFYWeight G ε₀ M) (by omega) ≤
          M + ∑ e ∈ T.erase G.eFY, withFYWeight G ε₀ 1 e := by
      intro T hT M hM
      have hεp := hεM_pos M hM
      have hεnn : ∀ e, 0 ≤ withFYWeight G ε₀ M e := fun e => le_of_lt (hεp e)
      have hT3 := (universal_lower_bounds_and_conserved_optima_existence n hn G hconn
        (withFYWeight G ε₀ M) hεnn).1
      have hfrac_le_tree : optFrac G (withFYWeight G ε₀ M) (by omega) ≤
          optTree G (withFYWeight G ε₀ M) (by omega) := hT3.2.2.2.2.1.trans hT3.2.2.2.2.2.1
      have htree_le_T : optTree G (withFYWeight G ε₀ M) (by omega) ≤
          treeCost G (withFYWeight G ε₀ M) (by omega) T := by
        unfold optTree
        refine csInf_le ⟨0, fun c ⟨S, _, hc⟩ => hc ▸ ?_⟩ ⟨T, hT, rfl⟩
        exact le_trans (Finset.sum_nonneg fun e _ => hεnn e)
          (Finset.le_sup' (fun r : Fin n => ∑ e ∈ treePathEdges G S r.castSucc r.succ,
            withFYWeight G ε₀ M e) (Finset.mem_univ ⟨0, by omega⟩))
      have hTcost_le : treeCost G (withFYWeight G ε₀ M) (by omega) T ≤
          ∑ e ∈ T, withFYWeight G ε₀ M e :=
        treeCost_le_sum_tree (by omega) G (withFYWeight G ε₀ M) hεnn T
      have hsum_eq : (∑ e ∈ T, withFYWeight G ε₀ M e) =
          M + ∑ e ∈ T.erase G.eFY, withFYWeight G ε₀ 1 e := by
        rw [← Finset.add_sum_erase T (withFYWeight G ε₀ M) hT.1]
        have hfy : withFYWeight G ε₀ M G.eFY = M := by simp [withFYWeight]
        rw [hfy]
        congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        have hne : e ≠ G.eFY := (Finset.mem_erase.mp he).1
        simp [withFYWeight, hne]
      exact ⟨hfrac_le_tree, htree_le_T.trans (hTcost_le.trans (le_of_eq hsum_eq))⟩
    have htend : Tendsto (fun M : ℝ =>
        optFrac G (withFYWeight G ε₀ M) (by omega) /
          optFree G (withFYWeight G ε₀ M) (by omega)) atTop (nhds 1) := by
      obtain ⟨T0, hT0⟩ := exists_fySpanningTree (by omega) G hconn
      set W : ℝ := ∑ e ∈ T0.erase G.eFY, withFYWeight G ε₀ 1 e
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun e _ => le_of_lt (hεM_pos 1 zero_lt_one e)
      have hupper_lim : Tendsto (fun M : ℝ => (1 : ℝ) + W / M) atTop (nhds 1) := by
        have h1 : Tendsto (fun M : ℝ => W / M) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using tendsto_const_nhds.add h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have hfree_pos : 0 < optFree G (withFYWeight G ε₀ M) (by omega) :=
          hM.trans_le (hfree_ge M hM)
        have hT3 := (universal_lower_bounds_and_conserved_optima_existence n hn G hconn
          (withFYWeight G ε₀ M) (fun e => le_of_lt (hεM_pos M hM e))).1
        rw [one_le_div hfree_pos]
        exact hT3.2.2.2.1
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        obtain ⟨hft, htw⟩ := htree_bound T0 hT0 M hM
        have hfree_geM := hfree_ge M hM
        have hfrac_nn : 0 ≤ optFrac G (withFYWeight G ε₀ M) (by omega) :=
          (le_of_lt hM).trans (hfree_geM.trans
            ((universal_lower_bounds_and_conserved_optima_existence n hn G hconn
              (withFYWeight G ε₀ M) (fun e => le_of_lt (hεM_pos M hM e))).1.2.2.2.1))
        calc optFrac G (withFYWeight G ε₀ M) (by omega) /
              optFree G (withFYWeight G ε₀ M) (by omega)
            ≤ optFrac G (withFYWeight G ε₀ M) (by omega) / M :=
              div_le_div_of_nonneg_left hfrac_nn hM hfree_geM
          _ ≤ (M + W) / M := div_le_div_of_nonneg_right (hft.trans htw) (le_of_lt hM)
          _ = 1 + W / M := by field_simp
    exact ⟨hfree_ge, htree_bound, htend⟩
  -- Part 2: C_{n+1} exact formula, (4, 1000) witness, and M -> 0+ limit
  have hcyc : ∀ M : ℝ, 0 < M →
      optFree (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) = 1 ∧
      optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) /
        optFree (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) =
        M / (n : ℝ) + 2 - 2 / (n : ℝ) := by
    intro M hM
    have hfree := cycle_optFree_eq_one n hn M hM
    have hfrac := (cycle_optFrac_eq_and_unique n hn M hM).1
    refine ⟨hfree, ?_⟩
    rw [hfree, hfrac, div_one]
    field_simp; ring
  have h4 : optFrac (cycleSpanGraph 4 (by omega)) (cycleWeights 4 (by omega) 1000) (by omega) /
      optFree (cycleSpanGraph 4 (by omega)) (cycleWeights 4 (by omega) 1000) (by omega) =
      503 / 2 := by
    have hfree := cycle_optFree_eq_one 4 (by omega) 1000 (by norm_num)
    have hfrac := (cycle_optFrac_eq_and_unique 4 (by omega) 1000 (by norm_num)).1
    rw [hfree, hfrac]
    norm_num
  have hlim0 : Tendsto (fun M : ℝ =>
      optFrac (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega) /
        optFree (cycleSpanGraph n hn) (cycleWeights n hn M) (by omega))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 2 / (n : ℝ))) := by
    have hlin : Tendsto (fun M : ℝ => M / (n : ℝ) + 2 - 2 / (n : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 2 / (n : ℝ))) := by
      have h0 : Tendsto (fun M : ℝ => M / (n : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (n : ℝ))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const (n : ℝ)
      have h1 := (h0.add (tendsto_const_nhds (x := (2 : ℝ)))).sub
        (tendsto_const_nhds (x := 2 / (n : ℝ)))
      simpa using h1
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact ((hcyc M hM).2).symm
  exact ⟨⟨hnonbridge, hbridge⟩, ⟨hcyc, h4, hlim0⟩⟩

end IntervalFlowRoundingGap
