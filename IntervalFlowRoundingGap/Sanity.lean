/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`IntervalFlowRoundingGap.Sanity`)

Affirmative and negative unit tests covering every public definition in `Challenge.lean`,
plus explicit hypothesis-satisfiability (non-vacuity) witnesses matching the exact binders of
all 12 compared theorems (`T1`-`T12`) in `Challenge.lean`.
-/

@[expose] public section

namespace IntervalFlowRoundingGap.Sanity

open IntervalFlowRoundingGap
open scoped ENNReal

/-! ### 1. SpanGraph, Directed Walks, Undirected Distance, and Connectivity Definitions -/

theorem spanGraph_and_walks_pos :
    (cycleSpanGraph 4 (Nat.le_add_left 2 2)).eFY.1 = (0, Fin.last 4) ∧
    (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) true rfl rfl (.nil 0)).arcs =
      [true] ∧
    (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) true rfl rfl (.nil 0)).weight
      (fun b => if b then 2 else -5) = 2 ∧
    HasNegDirCycle (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) (fun b => if b then 2 else -5) ∧
    (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) false rfl rfl (.nil 0)).intWeight
      (fun b => if b then 1 else -3) = -3 ∧
    HasNegIntDirCycle (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) (fun b => if b then 1 else -3) ∧
    undirArcSrc (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) ((cycleSpanGraph 2 (Nat.le_refl 2)).eFY, true) = 0 ∧
    undirArcDst (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) ((cycleSpanGraph 2 (Nat.le_refl 2)).eFY, true) = Fin.last 2 ∧
    UndirReachable (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) Finset.univ 0 (Fin.last 2) ∧
    UndirConnected (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) Finset.univ ∧
    (cycleSpanGraph 2 (Nat.le_refl 2)).IsConnected ∧
    baseQuarterlyGraph.ReachableWithoutFY 0 1 ∧
    reliefQuarterlyGraph.IsConnectedWithoutFY ∧
    dirDist (fun _ : Empty => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) 0 0 = 0 ∧
    undirDistOn (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) (cycleWeights 2 (Nat.le_refl 2) 10) Finset.univ 0 0 = 0 ∧
    undirDist (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 1 ∧
    undirDistWithoutFY (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 1 := by
  have hG2conn := cycleSpanGraph_isConnected 2 (Nat.le_refl 2)
  have hε2pos : ∀ e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge,
      0 < cycleWeights 2 (Nat.le_refl 2) 10 e := fun e => by
    unfold cycleWeights; split_ifs <;> norm_num
  have hT6 := (price_of_conservation_dichotomy 2 (Nat.le_refl 2) (cycleSpanGraph 2 (Nat.le_refl 2))
    hG2conn (fun _ => 1) (fun _ => zero_lt_one)).2.1 10 (by norm_num)
  have hT7 := cut_edge_collapse_and_semiannual_relief 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn (fun _ => 1) (fun _ => zero_le_one)
  have hd01 : undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
      (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 1 := by
    have hfree := (unbiased_flow_correspondence_and_unconstrained_minimax 2 (Nat.le_refl 2)
      (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn
      (cycleWeights 2 (Nat.le_refl 2) 10) hε2pos 0).2.2.2.2.2.1
    have hle : undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 ≤ 1 := by
      change undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) (0 : Fin 2).castSucc (0 : Fin 2).succ ≤ 1
      rw [← hT6.1, hfree]
      exact Finset.le_sup' (fun s : Fin 2 => undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) s.castSucc s.succ) (Finset.mem_univ 0)
    have hge : 1 ≤ undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 := by
      obtain ⟨⟨α, hunb, hα⟩, _⟩ := exists_unbiased_shortest_path
        (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn
        (cycleWeights 2 (Nat.le_refl 2) 10) (fun e => le_of_lt (hε2pos e)) 0
      change 1 ≤ undirDist (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) (0 : Fin 2).castSucc (0 : Fin 2).succ
      rw [← hα]
      have hrow := cycle_weightedL1_eq 2 (Nat.le_refl 2) 10 1 0 α hunb
      change weightedL1 (fun e => if e = (cycleSpanGraph 2 (Nat.le_refl 2)).eFY then 10 else 1) α ≥ 1
      rw [hrow]
      by_cases hc : 0 ≤ α (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
      · by_cases hc1 : α (cycleSpanGraph 2 (Nat.le_refl 2)).eFY ≤ 1
        · rw [abs_of_nonneg hc, abs_of_nonneg (by linarith)]; norm_num; linarith
        · rw [abs_of_nonneg hc, abs_of_neg (by linarith)]; norm_num; linarith
      · rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; norm_num; linarith
    exact le_antisymm hle hge
  have hdw01 : undirDistWithoutFY (cycleSpanGraph 2 (Nat.le_refl 2))
      (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 1 := by
    let S := Finset.univ.erase (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
    let e0 : S := ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0,
      Finset.mem_erase.mpr ⟨cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0, Finset.mem_univ _⟩⟩
    let w01 : DirWalk
        (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2)) 0 1 :=
      .cons (e0, true) rfl rfl (.nil 1)
    have hnoS : ¬ HasNegDirCycle
        (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) := by
      rintro ⟨_, c, hc⟩
      have hnn : ∀ {x y : Fin 3}
          (q : DirWalk (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
            (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2)) x y),
          0 ≤ q.weight (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) := by
        intro x y q
        induction q with
        | nil _ => simp [DirWalk.weight]
        | cons a _ _ _ ih => simp only [DirWalk.weight]; linarith [hε2pos a.1.1]
      linarith [hnn c]
    have hle : undirDistWithoutFY (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 ≤ 1 := by
      change dirDist (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) 0 1 ≤ 1
      have hbd := dirDist_le_weight _ _ _ hnoS w01
      have hw : w01.weight (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) = 1 := by
        simp [w01, DirWalk.weight, e0, cycleWeights, cycleAtomicEdge_ne_eFY]
      exact hbd.trans_eq hw
    have hge : 1 ≤ undirDistWithoutFY (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 := by
      change 1 ≤ dirDist (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2))
        (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) 0 1
      unfold dirDist
      apply le_csInf
      · exact ⟨1, ⟨w01, by simp [w01, DirWalk.weight, e0, cycleWeights, cycleAtomicEdge_ne_eFY]⟩⟩
      · rintro x ⟨p, rfl⟩
        cases p with
        | cons a _ _ rest =>
          have h1 : cycleWeights 2 (Nat.le_refl 2) 10 a.1.1 = 1 := by
            have hne : a.1.1 ≠ (cycleSpanGraph 2 (Nat.le_refl 2)).eFY := (Finset.mem_erase.mp a.1.2).1
            simp [cycleWeights, hne]
          have hnn : ∀ {x y : Fin 3}
              (q : DirWalk (undirArcSrc (fun e : S => e.1.1.1) (fun e => e.1.1.2))
                (undirArcDst (fun e : S => e.1.1.1) (fun e => e.1.1.2)) x y),
              0 ≤ q.weight (fun b => cycleWeights 2 (Nat.le_refl 2) 10 b.1.1) := by
            intro x y q
            induction q with
            | nil _ => simp [DirWalk.weight]
            | cons b _ _ _ ih => simp only [DirWalk.weight]; linarith [hε2pos b.1.1]
          simp only [DirWalk.weight, h1]; linarith [hnn rest]
    exact le_antisymm hle hge
  refine ⟨rfl, rfl, by simp [DirWalk.weight],
    ⟨0, .cons false rfl rfl (.nil 0), by simp [DirWalk.weight]⟩,
    rfl, ⟨0, .cons false rfl rfl (.nil 0), by decide⟩,
    rfl, rfl, hG2conn 0 (Fin.last 2), hG2conn, hG2conn, ?_,
    hT7.2.2.2.2.2.2.2.2.2.1, ?_, ?_, hd01, hdw01⟩
  · refine ⟨.cons (⟨⟨(0, 1), by decide⟩, by decide⟩, true) rfl rfl (.nil 1)⟩
  · exact dirDist_self _ _ _ (by
      rintro ⟨_, c, hc⟩
      cases c with
      | nil _ => simp [DirWalk.weight] at hc
      | cons a _ _ _ => exact a.elim) 0
  · exact dirDist_self _ _ _ (by
      rintro ⟨_, c, hc⟩
      have hnn : ∀ {x y : Fin 3}
          (q : DirWalk
            (undirArcSrc (fun e : (Finset.univ : Finset (cycleSpanGraph 2 (Nat.le_refl 2)).Edge) => e.1.1.1)
              (fun e => e.1.1.2))
            (undirArcDst (fun e : (Finset.univ : Finset (cycleSpanGraph 2 (Nat.le_refl 2)).Edge) => e.1.1.1)
              (fun e => e.1.1.2)) x y),
          0 ≤ q.weight (fun a => cycleWeights 2 (Nat.le_refl 2) 10 a.1.1) := by
        intro x y q
        induction q with
        | nil _ => simp [DirWalk.weight]
        | cons a _ _ _ ih => simp only [DirWalk.weight]; linarith [hε2pos a.1.1]
      linarith [hnn c]) 0

theorem spanGraph_and_walks_neg :
    ¬ ((cycleSpanGraph 4 (Nat.le_add_left 2 2)).eFY = cycleAtomicEdge 4 (Nat.le_add_left 2 2) 0 ∨
      (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) true rfl rfl (.nil 0)).arcs =
        [] ∨
      (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) true rfl rfl (.nil 0)).weight
        (fun b => if b then 2 else -5) = 0 ∨
      HasNegDirCycle (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) (fun _ => (1 : ℝ)) ∨
      (DirWalk.cons (src := fun _ : Bool => (0 : Fin 1)) (dst := fun _ => 0) false rfl rfl (.nil 0)).intWeight
        (fun b => if b then 1 else -3) = 0 ∨
      HasNegIntDirCycle (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) (fun _ => (2 : ℤ)) ∨
      Nonempty (DirWalk (fun _ : Empty => (0 : Fin 2)) (fun _ => 0) 0 1) ∨
      undirArcSrc (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
        (fun e => e.1.2) ((cycleSpanGraph 2 (Nat.le_refl 2)).eFY, true) = Fin.last 2 ∨
      undirArcDst (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
        (fun e => e.1.2) ((cycleSpanGraph 2 (Nat.le_refl 2)).eFY, true) = 0 ∨
      UndirReachable (fun _ : Empty => (0 : Fin 2)) (fun _ => 0) ∅ 0 1 ∨
      UndirConnected (fun _ : Empty => (0 : Fin 2)) (fun _ => 0) ∅ ∨
      (SpanGraph.mk (n := 2) {(0, 2)} (of_decide_eq_true rfl) (of_decide_eq_true rfl)).IsConnected ∨
      baseQuarterlyGraph.ReachableWithoutFY 0 (Fin.last 4) ∨
      baseQuarterlyGraph.IsConnectedWithoutFY ∨
      dirDist (fun _ : Empty => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) 0 0 = 1 ∨
      undirDistOn (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
        (fun e => e.1.2) (cycleWeights 2 (Nat.le_refl 2) 10) Finset.univ 0 0 = 1 ∨
      undirDist (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 0 ∨
      undirDistWithoutFY (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 1 = 0) := by
  have hpos := spanGraph_and_walks_pos
  have hT7 := cut_edge_collapse_and_semiannual_relief 4 (Nat.le_add_left 2 2) baseQuarterlyGraph
    (cut_edge_collapse_and_semiannual_relief 2 (Nat.le_refl 2) (cycleSpanGraph 2 (Nat.le_refl 2))
      (cycleSpanGraph_isConnected 2 (Nat.le_refl 2)) (fun _ => 1) (fun _ => zero_le_one)).2.1
    baseQuarterlyEps (fun e => by unfold baseQuarterlyEps; split_ifs <;> norm_num)
  have hbase_disc : ¬ baseQuarterlyGraph.IsConnectedWithoutFY := by
    intro hnb
    obtain ⟨p⟩ := hnb 0 (Fin.last 4)
    have hdeg := hT7.2.2.1
    have hcross : ∀ {u v : Fin 5}
        (q : DirWalk
          (undirArcSrc (fun e : (Finset.univ.erase baseQuarterlyGraph.eFY) => e.1.1.1)
            (fun e => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ.erase baseQuarterlyGraph.eFY) => e.1.1.1)
            (fun e => e.1.1.2)) u v),
        u ≠ Fin.last 4 → v ≠ Fin.last 4 := by
      intro u v q hu
      induction q with
      | nil _ => exact hu
      | @cons x y z a hs hd rest ih =>
        apply ih
        intro hy
        rcases a with ⟨⟨e, he⟩, b⟩
        have hne : e ≠ baseQuarterlyGraph.eFY := (Finset.mem_erase.mp he).1
        cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
        · have hlt := baseQuarterlyGraph.src_lt_dst e.1 e.2
          rw [hd, hy] at hlt
          exact absurd hlt (not_lt_of_ge (Fin.le_last _))
        · exact hne (hdeg e (hd.trans hy))
    exact hcross p (by decide) rfl
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · exact (cycleAtomicEdge_ne_eFY 4 (Nat.le_add_left 2 2) 0) h.symm
  · exact List.cons_ne_nil _ _ h
  · simp [DirWalk.weight] at h
  · rcases h with ⟨_, c, hc⟩
    have hnn : ∀ {u v : Fin 1} (p : DirWalk (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) u v),
        0 ≤ p.weight (fun _ => (1 : ℝ)) := by
      intro u v p
      induction p with
      | nil _ => simp [DirWalk.weight]
      | cons _ _ _ _ ih => simp only [DirWalk.weight]; linarith
    linarith [hnn c]
  · simp [DirWalk.intWeight] at h
  · rcases h with ⟨_, c, hc⟩
    have hnn : ∀ {u v : Fin 1} (p : DirWalk (fun _ : Bool => (0 : Fin 1)) (fun _ => 0) u v),
        0 ≤ p.intWeight (fun _ => (2 : ℤ)) := by
      intro u v p
      induction p with
      | nil _ => simp [DirWalk.intWeight]
      | cons _ _ _ _ ih => simp only [DirWalk.intWeight]; omega
    linarith [hnn c]
  · rcases h with ⟨p⟩; cases p with | cons a _ _ _ => exact a.elim
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases h with ⟨p⟩; cases p with | cons a _ _ _ => exact a.1.1.elim
  · rcases h 0 1 with ⟨p⟩; cases p with | cons a _ _ _ => exact a.1.1.elim
  · rcases h 0 1 with ⟨p⟩
    let Gdisc : SpanGraph 2 := SpanGraph.mk {(0, 2)} (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have hstay : ∀ {u v : Fin 3}
        (q : DirWalk
          (undirArcSrc (fun e : (Finset.univ : Finset Gdisc.Edge) => e.1.1.1)
            (fun e => e.1.1.2))
          (undirArcDst (fun e : (Finset.univ : Finset Gdisc.Edge) => e.1.1.1)
            (fun e => e.1.1.2)) u v),
        u ≠ 1 → v ≠ 1 := by
      intro u v q hu
      induction q with
      | nil _ => exact hu
      | cons a hs hd _ ih =>
        apply ih
        rcases a with ⟨⟨⟨⟨x, y⟩, hmem⟩, _⟩, b⟩
        simp only [Gdisc, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        cases b <;> simp only [undirArcSrc, undirArcDst] at hd <;> rw [← hd] <;> decide
    exact hstay p (by decide) rfl
  · exact (hT7.1.1 hbase_disc).2.1 h
  · exact hbase_disc h
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-! ### 2. Potentials, Flows, Estimators, Feasible Polyhedron, and Minimax Error -/

theorem flow_chebyshev_defs_pos :
    cumPotential (![(1 : ℝ), 2, 3]) (Fin.last 3) = 6 ∧
    spanVal (![(1 : ℝ), 2, 3]) (1, 3) = 5 ∧
    intCumPotential (![(1 : ℤ), -2, 4]) (Fin.last 3) = 3 ∧
    intSpanVal (![(1 : ℤ), -2, 4]) (0, 2) = -1 ∧
    linEst (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1 : ℝ)) (fun _ => 1) = 3 ∧
    weightedL1 (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1 : ℝ)) (fun _ => 1) = 3 ∧
    IsUnbiased (cycleSpanGraph 2 (Nat.le_refl 2)) 0 (cycleEqualSplit 2 (Nat.le_refl 2) 0) ∧
    IsConservedLin (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleEqualSplit 2 (Nat.le_refl 2)) ∧
    IsUnitFlowOn (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
      (fun e => e.1.2) 0 1 (cycleEqualSplit 2 (Nat.le_refl 2) 0) ∧
    IsUnitFlow (cycleSpanGraph 2 (Nat.le_refl 2)) 0 1 (cycleEqualSplit 2 (Nat.le_refl 2) 0) ∧
    (0 : Fin 2 → ℝ) ∈ FeasibleFlowPolytope (cycleSpanGraph 2 (Nat.le_refl 2))
      (cycleWeights 2 (Nat.le_refl 2) 10) 0 ∧
    (0 : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge → ℝ) ∈ ConsistentObs
      (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) ∧
    worstCaseErr (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0
        (linEst (cycleEqualSplit 2 (Nat.le_refl 2) 0)) =
      ENNReal.ofReal (weightedL1 (cycleWeights 2 (Nat.le_refl 2) 10)
        (cycleEqualSplit 2 (Nat.le_refl 2) 0)) ∧
    bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)) (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 0 ∧
    bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)) (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) =
      Fin.last 2 ∧
    bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0
      (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 10 ∧
    chebEst (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 0 = 0 ∧
    chebRadius (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 0 = 1 ∧
    undirWalkFlow
      (DirWalk.cons
        (src := undirArcSrc (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1) (fun e => e.1.2))
        (dst := undirArcDst (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1) (fun e => e.1.2))
        (cycleAtomicEdge 2 (Nat.le_refl 2) 0, true) rfl rfl (.nil 1))
      (cycleAtomicEdge 2 (Nat.le_refl 2) 0) = 1 := by
  have hG2conn := cycleSpanGraph_isConnected 2 (Nat.le_refl 2)
  have hε2pos : ∀ e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge,
      0 < cycleWeights 2 (Nat.le_refl 2) 10 e := fun e => by
    unfold cycleWeights; split_ifs <;> norm_num
  have hT1 := unbiased_flow_correspondence_and_unconstrained_minimax 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn (cycleWeights 2 (Nat.le_refl 2) 10) hε2pos 0
  have hT2 := chebyshev_radius_and_nonlinear_minimax 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn (cycleWeights 2 (Nat.le_refl 2) 10) hε2pos
  have hT5 := cycle_sharpness_and_nonlinear_conserved_bound 2 (Nat.le_refl 2) 10 (by norm_num)
  have hunb0 : IsUnbiased (cycleSpanGraph 2 (Nat.le_refl 2)) 0
      (cycleEqualSplit 2 (Nat.le_refl 2) 0) := hT5.2.1.2.1.1 0
  have huf0 : IsUnitFlow (cycleSpanGraph 2 (Nat.le_refl 2)) 0 1
      (cycleEqualSplit 2 (Nat.le_refl 2) 0) := hT1.1 _ |>.mp hunb0
  have hsum3 : (∑ _e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge, (1 : ℝ)) = 3 := by
    rw [sum_cycleSpanGraph_edges 2 (Nat.le_refl 2)]; simp; norm_num
  have hcheb0 : chebEst (cycleSpanGraph 2 (Nat.le_refl 2))
      (cycleWeights 2 (Nat.le_refl 2) 10) 0 0 = 0 := by
    have hproj := (hT2.2.1 0 hT2.2.2.1.2.1 0).1
    have hneg_mem : ∀ x : ℝ,
        x ∈ Set.Icc
          (-dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).succ (0 : Fin 2).castSucc)
          (dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).castSucc (0 : Fin 2).succ) →
        -x ∈ Set.Icc
          (-dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).succ (0 : Fin 2).castSucc)
          (dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
            (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).castSucc (0 : Fin 2).succ) := by
      intro x hx
      rw [← hproj] at hx ⊢
      rcases hx with ⟨q, hq, rfl⟩
      refine ⟨-q, fun e => ?_, rfl⟩
      have hsp : spanVal (-q) e.1 = -spanVal q e.1 := by
        simp only [spanVal, cumPotential, Pi.neg_apply, Fin.sum_univ_two]
        split_ifs <;> ring
      have he := hq e
      simp only [Pi.zero_apply, sub_zero] at he ⊢
      rw [hsp, abs_neg]
      exact he
    have h0mem : (0 : ℝ) ∈ Set.Icc
        (-dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).succ (0 : Fin 2).castSucc)
        (dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).castSucc (0 : Fin 2).succ) := by
      rw [← hproj]
      exact ⟨0, fun e => by simp [spanVal, cumPotential]; exact le_of_lt (hε2pos e), rfl⟩
    have hd_eq :
        dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).castSucc (0 : Fin 2).succ =
        dirDist (bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirDst (cycleSpanGraph 2 (Nat.le_refl 2)))
          (bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0) (0 : Fin 2).succ (0 : Fin 2).castSucc := by
      have h1 := (hneg_mem _ ⟨le_trans h0mem.1 h0mem.2, le_rfl⟩).1
      have h2 := (hneg_mem _ ⟨le_rfl, le_trans h0mem.1 h0mem.2⟩).2
      linarith
    unfold chebEst
    rw [hd_eq]; ring
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_, hunb0, hT5.2.1.2.1.2, huf0, huf0, ?_,
    hT2.2.2.1.2.1, hT1.2.1 _ hunb0, rfl, rfl, by simp [bidirWeight, cycleWeights], hcheb0, ?_, ?_⟩
  · simp [cumPotential, Fin.sum_univ_three]; norm_num
  · simp [spanVal, cumPotential, Fin.sum_univ_three]; norm_num
  · simp only [linEst, one_mul]; exact hsum3
  · simp only [weightedL1, abs_one, mul_one]; exact hsum3
  · intro e
    simp [spanVal, cumPotential]
    exact le_of_lt (hε2pos e)
  · rw [hT2.2.2.1.2.2 0]
    exact spanGraph_and_walks_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simp [undirWalkFlow]

theorem flow_chebyshev_defs_neg :
    ¬ (cumPotential (![(1 : ℝ), 2, 3]) (Fin.last 3) = 0 ∨
      spanVal (![(1 : ℝ), 2, 3]) (1, 3) = 0 ∨
      intCumPotential (![(1 : ℤ), -2, 4]) (Fin.last 3) = 0 ∨
      intSpanVal (![(1 : ℤ), -2, 4]) (0, 2) = 0 ∨
      linEst (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1 : ℝ)) (fun _ => 1) = 0 ∨
      weightedL1 (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1 : ℝ)) (fun _ => 1) = 0 ∨
      IsUnbiased (cycleSpanGraph 2 (Nat.le_refl 2)) 0 (fun _ => 0) ∨
      IsConservedLin (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ _ => 0) ∨
      IsUnitFlowOn (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1)
        (fun e => e.1.2) 0 1 (fun _ => 0) ∨
      IsUnitFlow (cycleSpanGraph 2 (Nat.le_refl 2)) 0 1 (fun _ => 0) ∨
      (fun _ : Fin 2 => (100 : ℝ)) ∈ FeasibleFlowPolytope (cycleSpanGraph 2 (Nat.le_refl 2))
        (cycleWeights 2 (Nat.le_refl 2) 10) 0 ∨
      (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge =>
        if e = (cycleSpanGraph 2 (Nat.le_refl 2)).eFY then (100 : ℝ) else 0) ∈
        ConsistentObs (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) ∨
      worstCaseErr (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0
        (linEst (cycleEqualSplit 2 (Nat.le_refl 2) 0)) = 0 ∨
      bidirSrc (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = Fin.last 2 ∨
      bidirDst (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 0 ∨
      bidirWeight (cycleWeights 2 (Nat.le_refl 2) 10) 0
        (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 0 ∨
      chebEst (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 0 = 1 ∨
      chebRadius (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10) 0 0 = 0 ∨
      undirWalkFlow
        (DirWalk.cons
          (src := undirArcSrc (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1) (fun e => e.1.2))
          (dst := undirArcDst (fun e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => e.1.1) (fun e => e.1.2))
          (cycleAtomicEdge 2 (Nat.le_refl 2) 0, true) rfl rfl (.nil 1))
        (cycleAtomicEdge 2 (Nat.le_refl 2) 0) = 0) := by
  have hpos := flow_chebyshev_defs_pos
  have hT5 := cycle_sharpness_and_nonlinear_conserved_bound 2 (Nat.le_refl 2) 10 (by norm_num)
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · linarith [hpos.1]
  · linarith [hpos.2.1]
  · exact absurd (hpos.2.2.1.symm.trans h) (by decide)
  · exact absurd (hpos.2.2.2.1.symm.trans h) (by decide)
  · linarith [hpos.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.1]
  · have hq := h (fun _ => 1); simp [linEst] at hq
  · have hcons := (isConservedLin_iff (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ _ => 0)).mp h
      (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
    simp at hcons
  · have hv := h 0; simp at hv
  · have hv := h 0; simp at hv
  · have he := h (cycleAtomicEdge 2 (Nat.le_refl 2) 0)
    have hsp : spanVal (fun _ : Fin 2 => (100 : ℝ)) (cycleAtomicEdge 2 (Nat.le_refl 2) 0).1 = 100 := by
      simp [spanVal, cumPotential, cycleAtomicEdge, Fin.sum_univ_two]
    have hw : cycleWeights 2 (Nat.le_refl 2) 10 (cycleAtomicEdge 2 (Nat.le_refl 2) 0) = 1 := by
      simp [cycleWeights, cycleAtomicEdge_ne_eFY]
    rw [hsp, hw] at he
    norm_num at he
  · rcases h with ⟨q, hq⟩
    have h0 := hq (cycleAtomicEdge 2 (Nat.le_refl 2) 0)
    have h1 := hq (cycleAtomicEdge 2 (Nat.le_refl 2) 1)
    have hF := hq (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
    have hsp0 : spanVal q (cycleAtomicEdge 2 (Nat.le_refl 2) 0).1 = q 0 := by
      simp [spanVal, cumPotential, cycleAtomicEdge, Fin.sum_univ_two]
    have hsp1 : spanVal q (cycleAtomicEdge 2 (Nat.le_refl 2) 1).1 = q 1 := by
      simp [spanVal, cumPotential, cycleAtomicEdge, Fin.sum_univ_two]
    have hspF : spanVal q (cycleSpanGraph 2 (Nat.le_refl 2)).eFY.1 = q 0 + q 1 := by
      simp [spanVal, cumPotential, SpanGraph.eFY, Fin.sum_univ_two]
    have hw0 : cycleWeights 2 (Nat.le_refl 2) 10 (cycleAtomicEdge 2 (Nat.le_refl 2) 0) = 1 := by
      simp [cycleWeights, cycleAtomicEdge_ne_eFY]
    have hw1 : cycleWeights 2 (Nat.le_refl 2) 10 (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 1 := by
      simp [cycleWeights, cycleAtomicEdge_ne_eFY]
    have hwF : cycleWeights 2 (Nat.le_refl 2) 10 (cycleSpanGraph 2 (Nat.le_refl 2)).eFY = 10 := by
      simp [cycleWeights]
    simp only [hsp0, hw0, cycleAtomicEdge_ne_eFY, ↓reduceIte, zero_sub, abs_neg] at h0
    simp only [hsp1, hw1, cycleAtomicEdge_ne_eFY, ↓reduceIte, zero_sub, abs_neg] at h1
    simp only [hspF, hwF, ↓reduceIte] at hF
    rw [abs_le] at h0 h1 hF
    linarith
  · have hw := hpos.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h] at hw
    have hwl : 0 < weightedL1 (cycleWeights 2 (Nat.le_refl 2) 10)
        (cycleEqualSplit 2 (Nat.le_refl 2) 0) := by
      have heq := cycle_weightedL1_eq 2 (Nat.le_refl 2) 10 1 0 (cycleEqualSplit 2 (Nat.le_refl 2) 0)
        (hT5.2.1.2.1.1 0)
      change weightedL1 (fun e => if e = (cycleSpanGraph 2 (Nat.le_refl 2)).eFY then 10 else 1)
        (cycleEqualSplit 2 (Nat.le_refl 2) 0) > 0
      rw [heq]
      simp [cycleEqualSplit]; norm_num
    exact absurd hw.symm (ne_of_gt (ENNReal.ofReal_pos.mpr hwl))
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-! ### 3. Contracted Graph, Trees, Feasibility, Optima, and Cycle/Unicyclic Witnesses -/

theorem contracted_tree_optima_pos :
    contractMap (n := 4) (Nat.zero_lt_succ 3) 2 = 2 ∧
    contractedSrc (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two)
      ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩ = 0 ∧
    contractedDst (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two)
      ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩ = 1 ∧
    contractedDist (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) 0 1 = 1 ∧
    IsContractedSpanningTree (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two)
      {⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩} ∧
    IsContractedMST (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two)
      {⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩} ∧
    IsFYSpanningTree (cycleSpanGraph 2 (Nat.le_refl 2))
      (liftContractedTree (cycleSpanGraph 2 (Nat.le_refl 2))
        {⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩}) ∧
    treePathEdges (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2) =
      {cycleAtomicEdge 2 (Nat.le_refl 2) 1} ∧
    treeFlow (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2)
      (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 1 ∧
    IsFeasibleFrac (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleEqualSplit 2 (Nat.le_refl 2)) ∧
    IsFeasibleInt (cycleSpanGraph 2 (Nat.le_refl 2))
      (treeFlowEst (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2))) ∧
    maxRowErr (Nat.zero_lt_two) (cycleWeights 2 (Nat.le_refl 2) 10)
      (cycleEqualSplit 2 (Nat.le_refl 2)) = 6 ∧
    treeCost (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) (cycleTree 2 (Nat.le_refl 2)) = 11 ∧
    optFree (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 1 ∧
    optFrac (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 6 ∧
    optInt (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 11 ∧
    optTree (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 11 ∧
    deltaAvg (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 1 ∧
    deltaMax (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
      (Nat.zero_lt_two) = 1 ∧
    cycleZeroAtomicWeights 2 (Nat.le_refl 2) 10 (cycleSpanGraph 2 (Nat.le_refl 2)).eFY = 10 ∧
    withFYWeight (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ => 1) 10
      (cycleSpanGraph 2 (Nat.le_refl 2)).eFY = 10 ∧
    unicyclicFiveEdgeGraph.IsConnected ∧
    unicyclicFiveEdgeEps unicyclicFiveEdgeGraph.eFY = 5 := by
  have hG2conn := cycleSpanGraph_isConnected 2 (Nat.le_refl 2)
  have hε2pos : ∀ e : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge,
      0 < cycleWeights 2 (Nat.le_refl 2) 10 e := fun e => by
    unfold cycleWeights; split_ifs <;> norm_num
  have hT5 := cycle_sharpness_and_nonlinear_conserved_bound 2 (Nat.le_refl 2) 10 (by norm_num)
  have hT6 := (price_of_conservation_dichotomy 2 (Nat.le_refl 2) (cycleSpanGraph 2 (Nat.le_refl 2))
    hG2conn (fun _ => 1) (fun _ => zero_lt_one)).2.1 10 (by norm_num)
  have hT3 := (universal_lower_bounds_and_conserved_optima_existence 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) hG2conn (cycleWeights 2 (Nat.le_refl 2) 10)
    (fun e => le_of_lt (hε2pos e))).1.2.1 (cycleTree 2 (Nat.le_refl 2)) (cycleTree_isFYSpanningTree 2 (Nat.le_refl 2))
  let G2 := cycleSpanGraph 2 (Nat.le_refl 2)
  let ε2 := cycleWeights 2 (Nat.le_refl 2) 10
  let e0 : G2.NonFYEdge :=
    ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩
  let T' : Finset G2.NonFYEdge := {e0}
  have hT'_tree : IsContractedSpanningTree G2 Nat.zero_lt_two T' := by
    refine ⟨fun u v => ?_, by simp [T']⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil 0⟩
    · exact ⟨.cons (⟨e0, Finset.mem_singleton_self e0⟩, true) rfl rfl (.nil 1)⟩
    · exact ⟨.cons (⟨e0, Finset.mem_singleton_self e0⟩, false) rfl rfl (.nil 0)⟩
    · exact ⟨.nil 1⟩
  have hT'_mst : IsContractedMST G2 ε2 Nat.zero_lt_two T' := by
    refine ⟨hT'_tree, fun S hS => ?_⟩
    have hcard : S.card = 1 := by have := hS.2; omega
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [T', Finset.sum_singleton, ε2, cycleWeights]
    rw [if_neg e0.2, if_neg s.2]
  have hT4 := contracted_mst_upper_bound_and_separation 2 (Nat.le_refl 2) G2 hG2conn ε2
    (fun e => le_of_lt (hε2pos e)) T' hT'_mst
  have hcd01 : contractedDist G2 ε2 Nat.zero_lt_two 0 1 = 1 := by
    let e0u : (Finset.univ : Finset G2.NonFYEdge) := ⟨e0, Finset.mem_univ _⟩
    let w01 : DirWalk
        (undirArcSrc (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
          (fun e => contractedDst G2 Nat.zero_lt_two e.1))
        (undirArcDst (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
          (fun e => contractedDst G2 Nat.zero_lt_two e.1)) 0 1 :=
      .cons (e0u, true) rfl rfl (.nil 1)
    have hno : ¬ HasNegDirCycle
        (undirArcSrc (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
          (fun e => contractedDst G2 Nat.zero_lt_two e.1))
        (undirArcDst (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
          (fun e => contractedDst G2 Nat.zero_lt_two e.1))
        (fun a => ε2 a.1.1.1) := by
      rintro ⟨_, c, hc⟩
      have hnn : ∀ {x y : Fin 2}
          (q : DirWalk
            (undirArcSrc (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
              (fun e => contractedDst G2 Nat.zero_lt_two e.1))
            (undirArcDst (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
              (fun e => contractedDst G2 Nat.zero_lt_two e.1)) x y),
          0 ≤ q.weight (fun a => ε2 a.1.1.1) := by
        intro x y q
        induction q with
        | nil _ => simp [DirWalk.weight]
        | cons a _ _ _ ih => simp only [DirWalk.weight]; linarith [hε2pos a.1.1.1]
      linarith [hnn c]
    have hle : contractedDist G2 ε2 Nat.zero_lt_two 0 1 ≤ 1 := by
      have hbd := dirDist_le_weight _ _ _ hno w01
      have hval : w01.weight (fun a => ε2 a.1.1.1) = 1 := by
        change (if e0.1 = G2.eFY then (10 : ℝ) else 1) + 0 = 1
        rw [add_zero, ite_eq_right_iff.mpr fun h => absurd h e0.2]
      exact hbd.trans_eq hval
    have hge : 1 ≤ contractedDist G2 ε2 Nat.zero_lt_two 0 1 := by
      unfold contractedDist undirDistOn dirDist
      apply le_csInf
      · refine ⟨1, ⟨w01, ?_⟩⟩
        change (if e0.1 = G2.eFY then (10 : ℝ) else 1) + 0 = 1
        rw [add_zero, ite_eq_right_iff.mpr fun h => absurd h e0.2]
      · rintro x ⟨p, rfl⟩
        cases p with
        | cons a _ _ rest =>
          have h1 : ε2 a.1.1.1 = 1 := by
            simp only [ε2, cycleWeights]
            exact if_neg a.1.1.2
          have hnn : ∀ {x y : Fin 2}
              (q : DirWalk
                (undirArcSrc (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
                  (fun e => contractedDst G2 Nat.zero_lt_two e.1))
                (undirArcDst (fun e : (Finset.univ : Finset G2.NonFYEdge) => contractedSrc G2 Nat.zero_lt_two e.1)
                  (fun e => contractedDst G2 Nat.zero_lt_two e.1)) x y),
              0 ≤ q.weight (fun b => ε2 b.1.1.1) := by
            intro x y q
            induction q with
            | nil _ => simp [DirWalk.weight]
            | cons b _ _ _ ih => simp only [DirWalk.weight]; linarith [hε2pos b.1.1.1]
          simp only [DirWalk.weight, h1]; linarith [hnn rest]
    exact le_antisymm hle hge
  have hcd10 : contractedDist G2 ε2 Nat.zero_lt_two 1 0 = 1 := by
    rw [← hcd01]
    exact undirDistOn_symm (contractedSrc G2 Nat.zero_lt_two) (contractedDst G2 Nat.zero_lt_two)
      (fun e => ε2 e.1) (fun e => le_of_lt (hε2pos e.1)) Finset.univ
      (contracted_connected Nat.zero_lt_two G2 hG2conn 1 0)
  have hda : deltaAvg G2 ε2 Nat.zero_lt_two = 1 := by
    unfold deltaAvg
    rw [Fin.sum_univ_two]
    change (contractedDist G2 ε2 Nat.zero_lt_two 0 1 + contractedDist G2 ε2 Nat.zero_lt_two 1 0) / 2 = 1
    rw [hcd01, hcd10]; norm_num
  have hdm : deltaMax G2 ε2 Nat.zero_lt_two = 1 := by
    have hle : deltaMax G2 ε2 Nat.zero_lt_two ≤ 1 := by
      unfold deltaMax
      apply Finset.sup'_le
      intro r _
      fin_cases r
      · change contractedDist G2 ε2 Nat.zero_lt_two 0 1 ≤ 1; linarith
      · change contractedDist G2 ε2 Nat.zero_lt_two 1 0 ≤ 1; linarith
    have hge : 1 ≤ deltaMax G2 ε2 Nat.zero_lt_two := by
      rw [← hda]; exact hT4.1.2.1
    exact le_antisymm hle hge
  have he1_mem : cycleAtomicEdge 2 (Nat.le_refl 2) 1 ∈ cycleTree 2 (Nat.le_refl 2) := by
    simp only [cycleTree, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have h10 := cycleAtomicEdge_injective 2 (Nat.le_refl 2) heq
    exact absurd h10 (by decide)
  let walk12 : DirWalk
      (undirArcSrc (fun e : (cycleTree 2 (Nat.le_refl 2)) => e.1.1.1) (fun e => e.1.1.2))
      (undirArcDst (fun e : (cycleTree 2 (Nat.le_refl 2)) => e.1.1.1) (fun e => e.1.1.2))
      1 (Fin.last 2) :=
    .cons (⟨cycleAtomicEdge 2 (Nat.le_refl 2) 1, he1_mem⟩, true) rfl rfl (.nil (Fin.last 2))
  have htf_all := treeFlow_eq_simple_walkFlow G2 (cycleTree_isFYSpanningTree 2 (Nat.le_refl 2))
    1 (Fin.last 2) walk12 (by simp [walk12, DirWalk.support])
  have htf1 : treeFlow G2 (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2)
      (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 1 := by
    have hR := htf_all.1 (cycleAtomicEdge 2 (Nat.le_refl 2) 1)
    have hwf : undirWalkFlow (liftTreeWalk walk12) (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 1 := by
      change (if cycleAtomicEdge 2 (Nat.le_refl 2) 1 = cycleAtomicEdge 2 (Nat.le_refl 2) 1 then (1 : ℝ) else 0) + 0 = 1
      simp
    rw [hwf] at hR
    exact_mod_cast hR
  have hpe1 : treePathEdges G2 (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2) =
      {cycleAtomicEdge 2 (Nat.le_refl 2) 1} := by
    ext e
    simp only [Finset.mem_singleton]
    have habs := htf_all.2 e
    have hR := htf_all.1 e
    rw [hR] at habs
    by_cases he : e = cycleAtomicEdge 2 (Nat.le_refl 2) 1
    · have hwf : undirWalkFlow (liftTreeWalk walk12) e = 1 := by
        subst he
        change (if cycleAtomicEdge 2 (Nat.le_refl 2) 1 = cycleAtomicEdge 2 (Nat.le_refl 2) 1 then (1 : ℝ) else 0) + 0 = 1
        simp
      rw [hwf, abs_one] at habs
      split_ifs at habs with hmem
      · exact ⟨fun _ => he, fun _ => hmem⟩
      · norm_num at habs
    · have hwf : undirWalkFlow (liftTreeWalk walk12) e = 0 := by
        change (if e = cycleAtomicEdge 2 (Nat.le_refl 2) 1 then (1 : ℝ) else 0) + 0 = 0
        rw [add_zero, ite_eq_right_iff.mpr fun h => absurd h he]
      rw [hwf, abs_zero] at habs
      split_ifs at habs with hmem
      · norm_num at habs
      · exact ⟨fun h => absurd h hmem, fun h => absurd h he⟩
  have htc : treeCost G2 ε2 Nat.zero_lt_two (cycleTree 2 (Nat.le_refl 2)) = 11 := by
    have hle : treeCost G2 ε2 Nat.zero_lt_two (cycleTree 2 (Nat.le_refl 2)) ≤ 11 := by
      have hb := cycleTree_cost_le 2 (Nat.le_refl 2) 10 1 (by norm_num) zero_le_one
      change treeCost G2 ε2 Nat.zero_lt_two (cycleTree 2 (Nat.le_refl 2)) ≤ _ at hb
      norm_num at hb; linarith
    have hge : 11 ≤ treeCost G2 ε2 Nat.zero_lt_two (cycleTree 2 (Nat.le_refl 2)) := by
      have ho : optTree G2 ε2 Nat.zero_lt_two ≤
          treeCost G2 ε2 Nat.zero_lt_two (cycleTree 2 (Nat.le_refl 2)) := by
        unfold optTree
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro _ ⟨T, _, rfl⟩
          unfold treeCost
          exact Finset.le_sup'_of_le _ (Finset.mem_univ 0)
            (Finset.sum_nonneg fun e _ => le_of_lt (hε2pos e))
        · exact ⟨cycleTree 2 (Nat.le_refl 2), cycleTree_isFYSpanningTree 2 (Nat.le_refl 2), rfl⟩
      rw [hT5.1.2.2] at ho; norm_num at ho; linarith
    exact le_antisymm hle hge
  refine ⟨by decide, by decide, by decide, hcd01, hT'_tree, hT'_mst, hT4.1.2.2.1, hpe1, htf1,
    hT5.2.1.2.1, hT3.1, ?_, htc, hT6.1, ?_, ?_, ?_, hda, hdm,
    by simp [cycleZeroAtomicWeights], by simp [withFYWeight], hT4.2.2.2.1,
    by unfold unicyclicFiveEdgeEps; rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]⟩
  · rw [hT5.2.1.2.2.1]; norm_num
  · rw [hT5.2.1.1]; norm_num
  · rw [hT5.1.2.1]; norm_num
  · rw [hT5.1.2.2]; norm_num

theorem contracted_tree_optima_neg :
    ¬ (contractMap (n := 4) (Nat.zero_lt_succ 3) 2 = 0 ∨
      contractedSrc (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two)
        ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩ = 1 ∨
      contractedDst (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two)
        ⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩ = 0 ∨
      contractedDist (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) 0 1 = 0 ∨
      IsContractedSpanningTree (cycleSpanGraph 2 (Nat.le_refl 2)) (Nat.zero_lt_two) ∅ ∨
      IsContractedMST (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) ∅ ∨
      liftContractedTree (cycleSpanGraph 2 (Nat.le_refl 2))
        {⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩} = ∅ ∨
      IsFYSpanningTree (cycleSpanGraph 2 (Nat.le_refl 2)) ∅ ∨
      treePathEdges (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2) = ∅ ∨
      treeFlow (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2)
        (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 0 ∨
      treeFlowEst (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1
        (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 0 ∨
      IsFeasibleFrac (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ _ => 0) ∨
      IsFeasibleInt (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ _ => 0) ∨
      maxRowErr (Nat.zero_lt_two) (cycleWeights 2 (Nat.le_refl 2) 10)
        (cycleEqualSplit 2 (Nat.le_refl 2)) = 0 ∨
      treeCost (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) (cycleTree 2 (Nat.le_refl 2)) = 0 ∨
      optFree (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      optFrac (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      optInt (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      optTree (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      deltaAvg (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      deltaMax (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleWeights 2 (Nat.le_refl 2) 10)
        (Nat.zero_lt_two) = 0 ∨
      cycleZeroAtomicWeights 2 (Nat.le_refl 2) 10 (cycleSpanGraph 2 (Nat.le_refl 2)).eFY = 0 ∨
      withFYWeight (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ => 1) 10
        (cycleSpanGraph 2 (Nat.le_refl 2)).eFY = 0 ∨
      unicyclicFiveEdgeGraph.edges = ∅ ∨
      unicyclicFiveEdgeEps unicyclicFiveEdgeGraph.eFY = 0) := by
  have hpos := contracted_tree_optima_pos
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · linarith [hpos.2.2.2.1]
  · have hc := h.2; simp at hc
  · have hc := h.1.2; simp at hc
  · have hm : (cycleSpanGraph 2 (Nat.le_refl 2)).eFY ∈
        liftContractedTree (cycleSpanGraph 2 (Nat.le_refl 2))
          {⟨cycleAtomicEdge 2 (Nat.le_refl 2) 0, cycleAtomicEdge_ne_eFY 2 (Nat.le_refl 2) 0⟩} :=
      Finset.mem_insert_self _ _
    rw [h] at hm; exact Finset.notMem_empty _ hm
  · exact Finset.notMem_empty _ h.1
  · rw [hpos.2.2.2.2.2.2.2.1] at h; exact Finset.singleton_ne_empty _ h
  · linarith [hpos.2.2.2.2.2.2.2.2.1]
  · change treeFlow (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleTree 2 (Nat.le_refl 2)) 1 (Fin.last 2)
      (cycleAtomicEdge 2 (Nat.le_refl 2) 1) = 0 at h
    have h1 := hpos.2.2.2.2.2.2.2.2.1; omega
  · have hcons := (isConservedLin_iff (cycleSpanGraph 2 (Nat.le_refl 2)) (fun _ _ => 0)).mp h.2
      (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
    simp at hcons
  · have hcons := (isConservedLin_iff (cycleSpanGraph 2 (Nat.le_refl 2))
      (fun _ _ => ((0 : ℤ) : ℝ))).mp h.2 (cycleSpanGraph 2 (Nat.le_refl 2)).eFY
    simp at hcons
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · have hm := unicyclicFiveEdgeGraph.mem_eFY; rw [h] at hm; exact Finset.notMem_empty _ hm
  · linarith [hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-! ### 4. Bridge Relief, Greedy Prefix, and Witness Graph Definitions -/

theorem bridge_and_greedy_defs_pos :
    baseQuarterlyEps baseQuarterlyGraph.eFY = 500000 ∧
    reliefQuarterlyEps reliefQuarterlyGraph.eFY = 500000 ∧
    IsPrefixQuarterGraph baseQuarterlyGraph ∧
    greedyCumAux baseQuarterlyGraph 0 (Nat.zero_le 4) = some [] ∧
    greedyTrailingAtomic baseQuarterlyGraph ⟨3, Nat.lt_succ_self 3⟩ 0 (Nat.zero_lt_succ 3) = some [] ∧
    greedyFindPrefixFrom baseQuarterlyGraph ⟨3, Nat.lt_succ_self 3⟩ 1 3 rfl =
      some [baseQuarterlyGraph.eFY] ∧
    greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, Nat.lt_succ_self 3⟩ = some 1000000 ∧
    greedyPrefixEdges (suffixStarGraph 3 (by decide)) ⟨0, Nat.zero_lt_succ 2⟩ = none ∧
    (prefixFinalWitnessGraph 3 (Nat.le_refl 3)).IsConnected ∧
    (prefixMidWitnessGraph 4 (Nat.le_refl 4)).IsConnected ∧
    (suffixStarGraph 3 (by decide)).IsConnected ∧
    (generalPrefixWitnessGraph 4 (Nat.le_refl 4)).IsConnected ∧
    prefixFinalWitnessEps 3 (Nat.le_refl 3) 1 5 (prefixFinalWitnessGraph 3 (Nat.le_refl 3)).eFY = 1 ∧
    prefixMidWitnessEps 4 (Nat.le_refl 4) 1 5 (prefixMidWitnessGraph 4 (Nat.le_refl 4)).eFY = 1 ∧
    generalPrefixWitnessEps 4 (Nat.le_refl 4) 1 5 (generalPrefixWitnessGraph 4 (Nat.le_refl 4)).eFY = 5 := by
  have hT7 := cut_edge_collapse_and_semiannual_relief 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleSpanGraph_isConnected 2 (Nat.le_refl 2))
    (fun _ => 1) (fun _ => zero_le_one)
  have hT8_3 := greedy_prefix_suboptimality_and_incompleteness 3 1 2 zero_lt_one (by norm_num)
  have hT8_4 := greedy_prefix_suboptimality_and_incompleteness 4 1 2 zero_lt_one (by norm_num)
  refine ⟨by simp [baseQuarterlyEps, SpanGraph.eFY],
    by simp [reliefQuarterlyEps, SpanGraph.eFY], ?_, rfl, rfl, ?_,
    hT7.2.2.2.1, ((hT8_3.2.2.1 (Nat.le_refl 3)).2 ⟨0, Nat.zero_lt_succ 2⟩ (by decide)).2.2,
    (hT8_3.1 (Nat.le_refl 3)).2.1, (hT8_4.2.1 (Nat.le_refl 4)).2.1,
    (hT8_3.2.2.1 (Nat.le_refl 3)).1, (hT8_4.2.2.2 (Nat.le_refl 4)).2.1,
    by simp [prefixFinalWitnessEps, SpanGraph.eFY],
    by simp [prefixMidWitnessEps, SpanGraph.eFY],
    by simp [generalPrefixWitnessEps, SpanGraph.eFY]⟩
  · intro e he
    simp only [baseQuarterlyGraph, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

theorem bridge_and_greedy_defs_neg :
    ¬ (baseQuarterlyEps baseQuarterlyGraph.eFY = 0 ∨
      reliefQuarterlyEps reliefQuarterlyGraph.eFY = 0 ∨
      IsPrefixQuarterGraph reliefQuarterlyGraph ∨
      greedyCumAux baseQuarterlyGraph 0 (Nat.zero_le 4) = none ∨
      greedyTrailingAtomic baseQuarterlyGraph ⟨3, Nat.lt_succ_self 3⟩ 0 (Nat.zero_lt_succ 3) = none ∨
      greedyFindPrefixFrom baseQuarterlyGraph ⟨3, Nat.lt_succ_self 3⟩ 1 3 rfl = none ∨
      greedyPrefixErr baseQuarterlyGraph baseQuarterlyEps ⟨3, Nat.lt_succ_self 3⟩ = none ∨
      greedyPrefixEdges (suffixStarGraph 3 (by decide)) ⟨0, Nat.zero_lt_succ 2⟩ = some [] ∨
      ((⟨2, by decide⟩ : Fin 4), Fin.last 3) ∈ (prefixFinalWitnessGraph 3 (Nat.le_refl 3)).edges ∨
      ((⟨2, by decide⟩ : Fin 5), (⟨3, by decide⟩ : Fin 5)) ∈ (prefixMidWitnessGraph 4 (Nat.le_refl 4)).edges ∨
      ((0 : Fin 4), (1 : Fin 4)) ∈ (suffixStarGraph 3 (by decide)).edges ∨
      ((⟨3, by decide⟩ : Fin 5), Fin.last 4) ∈ (generalPrefixWitnessGraph 4 (Nat.le_refl 4)).edges ∨
      prefixFinalWitnessEps 3 (Nat.le_refl 3) 1 5 (prefixFinalWitnessGraph 3 (Nat.le_refl 3)).eFY = 5 ∨
      prefixMidWitnessEps 4 (Nat.le_refl 4) 1 5 (prefixMidWitnessGraph 4 (Nat.le_refl 4)).eFY = 5 ∨
      generalPrefixWitnessEps 4 (Nat.le_refl 4) 1 5 (generalPrefixWitnessGraph 4 (Nat.le_refl 4)).eFY = 1) := by
  have hpos := bridge_and_greedy_defs_pos
  have hT8_3 := greedy_prefix_suboptimality_and_incompleteness 3 1 2 zero_lt_one (by norm_num)
  have hT8_4 := greedy_prefix_suboptimality_and_incompleteness 4 1 2 zero_lt_one (by norm_num)
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · linarith [hpos.1]
  · linarith [hpos.2.1]
  · have h24 := h (2, 4) (by decide); revert h24; decide
  · exact Option.some_ne_none _ (hpos.2.2.2.1.symm.trans h)
  · exact Option.some_ne_none _ (hpos.2.2.2.2.1.symm.trans h)
  · exact Option.some_ne_none _ (hpos.2.2.2.2.2.1.symm.trans h)
  · exact Option.some_ne_none _ (hpos.2.2.2.2.2.2.1.symm.trans h)
  · exact Option.some_ne_none _ (h.symm.trans hpos.2.2.2.2.2.2.2.1)
  · exact (hT8_3.1 (Nat.le_refl 3)).2.2.2.1 h
  · exact (hT8_4.2.1 (Nat.le_refl 4)).2.2.2.1 h
  · exact ((hT8_3.2.2.1 (Nat.le_refl 3)).2 ⟨0, Nat.zero_lt_succ 2⟩ (by decide)).1 h
  · exact (hT8_4.2.2.2 (Nat.le_refl 4)).2.2.1 h
  · simp [prefixFinalWitnessEps, SpanGraph.eFY] at h
  · simp [prefixMidWitnessEps, SpanGraph.eFY] at h
  · simp [generalPrefixWitnessEps, SpanGraph.eFY] at h

/-! ### 5. Round-Half-Up, Total Unimodularity, and Sign-Gate Witness Definitions -/

theorem rhu_and_signGate_defs_pos :
    roundHalfUp 1000 500 = 1000 ∧
    roundHalfUp 1000 499 = 0 ∧
    roundHalfUp 1000 (-500) = 0 ∧
    roundHalfUp 1000 (-501) = -1000 ∧
    rhuArcWeight (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000) (fun _ => 1000)
      (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 1499 ∧
    fwdYSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1000 : ℤ))
      [Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 1000 ∧
    bwdYSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1000 : ℤ))
      [Sum.inr (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 1000 ∧
    fwdBSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000)
      [Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 499 ∧
    bwdASum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000)
      [Sum.inr (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 500 ∧
    quarterlyMixedUnits (cycleAtomicEdge 4 (Nat.le_add_left 2 2) 0) = 1000 ∧
    nonnegRHUSrc (cycleSpanGraph 2 (Nat.le_refl 2))
      (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = 0 ∧
    nonnegRHUDst (cycleSpanGraph 2 (Nat.le_refl 2))
      (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = Fin.last 2 ∧
    nonnegRHUWeight (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000) (fun _ => 1000)
      (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = 1499 ∧
    IsTotallyUnimodular (nonnegFullConstraintMatrix (cycleSpanGraph 2 (Nat.le_refl 2))) ∧
    IsTotallyUnimodular (nonnegConstraintMatrix (cycleSpanGraph 2 (Nat.le_refl 2))) ∧
    signGateFiveEdgeGraph.IsConnected ∧
    signGateFalseRefusalUnits signGateFiveEdgeGraph.eFY = 1000000 ∧
    signGateFalseRefusalObs signGateFiveEdgeGraph.eFY = 10000000 ∧
    signGateCycleInconsistentObs signGateFiveEdgeGraph.eFY = 15000 ∧
    signGateMonoGraph.IsConnected ∧
    signGateMonoObs signGateMonoGraph.eFY = 2000000 := by
  have hT10 := nonneg_integer_consistency_and_sign_gate_failures 2 (Nat.le_refl 2)
    (cycleSpanGraph 2 (Nat.le_refl 2)) (cycleSpanGraph_isConnected 2 (Nat.le_refl 2))
    (fun _ => 1) (fun _ => Nat.le_refl 1) (fun _ => 0) (fun _ => dvd_zero _)
  exact ⟨by decide, by decide, by decide, by decide,
    by simp [rhuArcWeight], by simp [fwdYSum], by simp [bwdYSum],
    by simp [fwdBSum], by simp [bwdASum],
    by simp [quarterlyMixedUnits, cycleAtomicEdge],
    rfl, rfl, by simp [nonnegRHUWeight, rhuArcWeight], hT10.1.1, hT10.1.2.1, hT10.2.1.2.1,
    by decide, by decide, by decide, hT10.2.2.2.1, by decide⟩

theorem rhu_and_signGate_defs_neg :
    ¬ (roundHalfUp 1000 499 = 1000 ∨
      rhuArcWeight (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000) (fun _ => 1000)
        (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY) = 0 ∨
      fwdYSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1000 : ℤ))
        [Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 0 ∨
      bwdYSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => (1000 : ℤ))
        [Sum.inr (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 0 ∨
      fwdBSum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000)
        [Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 0 ∨
      bwdASum (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000)
        [Sum.inr (cycleSpanGraph 2 (Nat.le_refl 2)).eFY] = 0 ∨
      quarterlyMixedUnits (cycleAtomicEdge 4 (Nat.le_add_left 2 2) 0) = 1 ∨
      nonnegRHUSrc (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = Fin.last 2 ∨
      nonnegRHUDst (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = 0 ∨
      nonnegRHUWeight (fun _ : (cycleSpanGraph 2 (Nat.le_refl 2)).Edge => 1000) (fun _ => 1000)
        (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) = 0 ∨
      nonnegFullConstraintMatrix (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) 0 = 1 ∨
      nonnegConstraintMatrix (cycleSpanGraph 2 (Nat.le_refl 2))
        (Sum.inl (Sum.inl (cycleSpanGraph 2 (Nat.le_refl 2)).eFY)) 0 = 1 ∨
      IsTotallyUnimodular (Matrix.of ![![(2 : ℤ)]]) ∨
      signGateFiveEdgeGraph.edges = ∅ ∨
      signGateFalseRefusalUnits signGateFiveEdgeGraph.eFY = 1 ∨
      signGateFalseRefusalObs signGateFiveEdgeGraph.eFY = 0 ∨
      signGateCycleInconsistentObs signGateFiveEdgeGraph.eFY = 0 ∨
      signGateMonoGraph.edges = ∅ ∨
      signGateMonoObs signGateMonoGraph.eFY = 0) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · revert h; decide
  · simp [rhuArcWeight] at h
  · simp [fwdYSum] at h
  · simp [bwdYSum] at h
  · simp [fwdBSum] at h
  · simp [bwdASum] at h
  · simp [quarterlyMixedUnits, cycleAtomicEdge] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simp [nonnegRHUWeight, rhuArcWeight] at h
  · simp [nonnegFullConstraintMatrix, nonnegRHUDst, nonnegRHUSrc, bidirDst, bidirSrc, SpanGraph.eFY] at h
  · simp [nonnegConstraintMatrix, nonnegRHUDst, nonnegRHUSrc, bidirDst, bidirSrc, SpanGraph.eFY] at h
  · have h1 := h 1 (fun _ => 0) (fun _ => 0); simp at h1
  · have hm := signGateFiveEdgeGraph.mem_eFY; rw [h] at hm; exact Finset.notMem_empty _ hm
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · have hm := signGateMonoGraph.mem_eFY; rw [h] at hm; exact Finset.notMem_empty _ hm
  · revert h; decide

/-! ### 6. Multi-Scale Tolerance and Greedy Clique Partition Definitions -/

theorem multiscale_and_clique_defs_pos :
    inferredScale 10 3 1000 = 1000 ∧
    inferredScale 10 3 1500 = 100 ∧
    simBK 10 3 500 1000 ∧
    simBK 10 3 1000 1499 ∧
    maxPosDrift 10 3 = 3 - 2 / 1000 ∧
    maxPosDrift 2 1 = 2 ∧
    maxPosDrift 2 2 = 4 ∧
    greedyInsert (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) [] 0 = [{0}] ∧
    greedyCliquePartition (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) [0, 1] =
      ({{0, 1}} : Finset (Finset (Fin 2))) ∧
    IsClusterGraph (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
    tagCompatAdj 10 3 1 (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
      (fun t _ => if t = 0 then 500 else 1000) 0 1 := by
  have hT11 := multiscale_tolerance_transitivity_and_drift 10 3 (by omega) ⟨5, rfl⟩ (by omega)
  have h4 := hT11.2.2.2.2.1 (by omega)
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · simpa using h4.2.2.2.1
  · simpa using h4.2.2.2.2.1
  · norm_num [maxPosDrift]
  · norm_num [maxPosDrift]
  · norm_num [maxPosDrift]
  · intro a b c hab hbc hac; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · refine ⟨by decide, by decide, fun sp _ => ?_⟩
    simpa using h4.2.2.2.1

theorem multiscale_and_clique_defs_neg :
    ¬ (inferredScale 10 3 1500 = 1000 ∨
      simBK 10 3 500 1499 ∨
      maxPosDrift 2 2 = 2 ∨
      greedyInsert (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) [] 0 = [] ∨
      greedyCliquePartition (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) [0, 1] = ∅ ∨
      IsClusterGraph (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
        (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∨
      tagCompatAdj 10 3 1 (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
        (fun t _ => if t = 0 then 500 else 1499) 0 1) := by
  have hT11 := multiscale_tolerance_transitivity_and_drift 10 3 (by omega) ⟨5, rfl⟩ (by omega)
  have h4 := hT11.2.2.2.2.1 (by omega)
  rintro (h | h | h | h | h | h | h)
  · revert h; decide
  · exact h4.2.2.2.2.2.1 (by simpa using h)
  · norm_num [maxPosDrift] at h
  · revert h; decide
  · revert h; decide
  · have h02 := h 0 1 2 (by decide) (by decide) (by decide); revert h02; decide
  · exact h4.2.2.2.2.2.1 (by simpa using h.2.2 0 (by decide))

/-! ### 7. Hypothesis-Satisfiability (Non-Vacuity) Witnesses for All 12 Compared Theorems -/

theorem unbiased_flow_correspondence_and_unconstrained_minimax_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε : G.Edge → ℝ) (_ : ∀ e : G.Edge, 0 < ε e) (_ : Fin n), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => zero_lt_one, 0, trivial⟩

theorem chebyshev_radius_and_nonlinear_minimax_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε : G.Edge → ℝ) (_ : ∀ e : G.Edge, 0 < ε e), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => zero_lt_one, trivial⟩

theorem universal_lower_bounds_and_conserved_optima_existence_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε : G.Edge → ℝ) (_ : ∀ e : G.Edge, 0 ≤ ε e), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => zero_le_one, trivial⟩

theorem contracted_mst_upper_bound_and_separation_nonvacuous :
    ∃ (n : ℕ) (hn : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε : G.Edge → ℝ) (_ : ∀ e : G.Edge, 0 ≤ ε e)
      (T' : Finset G.NonFYEdge) (_ : IsContractedMST G ε (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) T'), True := by
  let G := cycleSpanGraph 2 le_rfl
  let e0 : G.NonFYEdge := ⟨cycleAtomicEdge 2 le_rfl 0, cycleAtomicEdge_ne_eFY 2 le_rfl 0⟩
  refine ⟨2, le_rfl, G, cycleSpanGraph_isConnected 2 le_rfl, fun _ => 1, fun _ => zero_le_one,
    {e0}, ?_, trivial⟩
  refine ⟨⟨fun u v => ?_, by simp⟩, fun S hS => ?_⟩
  · fin_cases u <;> fin_cases v
    · exact ⟨.nil 0⟩
    · exact ⟨.cons (⟨e0, Finset.mem_singleton_self e0⟩, true) rfl rfl (.nil 1)⟩
    · exact ⟨.cons (⟨e0, Finset.mem_singleton_self e0⟩, false) rfl rfl (.nil 0)⟩
    · exact ⟨.nil 1⟩
  · have hcard : S.card = 1 := by have := hS.2; omega
    simp [hcard]

theorem cycle_sharpness_and_nonlinear_conserved_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (M : ℝ) (_ : 0 < M), True :=
  ⟨2, le_rfl, 1, zero_lt_one, trivial⟩

theorem price_of_conservation_dichotomy_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε₀ : G.NonFYEdge → ℝ) (_ : ∀ e : G.NonFYEdge, 0 < ε₀ e), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => zero_lt_one, trivial⟩

theorem cut_edge_collapse_and_semiannual_relief_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (ε : G.Edge → ℝ) (_ : ∀ e : G.Edge, 0 ≤ ε e), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => zero_le_one, trivial⟩

theorem greedy_prefix_suboptimality_and_incompleteness_nonvacuous :
    ∃ (_ : ℕ) (εMin εMax : ℝ) (_ : 0 < εMin) (_ : εMin ≤ εMax), True :=
  ⟨4, 1, 2, zero_lt_one, by norm_num, trivial⟩

theorem half_open_round_half_up_cycle_consistency_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (u : G.Edge → ℕ) (_ : ∀ e : G.Edge, 1 ≤ u e)
      (y : G.Edge → ℤ) (_ : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => le_rfl, fun _ => 0, fun _ => dvd_zero _, trivial⟩

theorem nonneg_integer_consistency_and_sign_gate_failures_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SpanGraph n) (_ : G.IsConnected)
      (u : G.Edge → ℕ) (_ : ∀ e : G.Edge, 1 ≤ u e)
      (y : G.Edge → ℤ) (_ : ∀ e : G.Edge, ((u e : ℤ) ∣ y e)), True :=
  ⟨2, le_rfl, cycleSpanGraph 2 le_rfl, cycleSpanGraph_isConnected 2 le_rfl,
    fun _ => 1, fun _ => le_rfl, fun _ => 0, fun _ => dvd_zero _, trivial⟩

theorem multiscale_tolerance_transitivity_and_drift_nonvacuous :
    ∃ (B K : ℕ) (_ : 2 ≤ B) (_ : Even B) (_ : 1 ≤ K), True :=
  ⟨10, 3, by omega, ⟨5, rfl⟩, by omega, trivial⟩

theorem greedy_clique_partition_cluster_characterization_nonvacuous :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (adj : L → L → Prop) (_ : DecidableRel adj)
      (_ : ∀ x : L, ¬ adj x x) (_ : ∀ x y : L, adj x y → adj y x)
      (B K s : ℕ) (_ : 2 ≤ B) (_ : Even B) (_ : 1 ≤ K) (_ : 1 ≤ s), True :=
  ⟨Fin 2, inferInstance, inferInstance, fun x y => x ≠ y, inferInstance,
    fun _ h => h rfl, fun _ _ h => h.symm, 10, 3, 1, by omega, ⟨5, rfl⟩, by omega, le_rfl, trivial⟩

end IntervalFlowRoundingGap.Sanity
