/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.BridgeRelief
public import IntervalFlowRoundingGap.ContractedMst
public import IntervalFlowRoundingGap.CycleSharpness
public import IntervalFlowRoundingGap.Defs
public import IntervalFlowRoundingGap.FlowOpt
public import IntervalFlowRoundingGap.GreedyPrefix
public import IntervalFlowRoundingGap.GreedyPrefixHelpers
public import IntervalFlowRoundingGap.IntegerConsistency
public import IntervalFlowRoundingGap.MultiscaleDrift
public import IntervalFlowRoundingGap.Paths
public import IntervalFlowRoundingGap.Trees

/-!
# Interval Flow Rounding Gap (`IntervalFlowRoundingGap`)

Top-level umbrella module re-exporting all definitions and pure-kernel Lean 4 proofs of the
12 compared theorems (`T1`-`T12`) on conserved minimax rounding disaggregation, the contracted-MST
integrality gap bound, cycle sharpness, price of conservation dichotomy, bridge collapse and
semiannual relief, greedy cumulative-prefix suboptimality, half-open round-half-up integer cycle
consistency, non-negative integer consistency and sign-gate failures, multiscale tolerance
transitivity and drift, and greedy clique tag-partitioning cluster characterization.
-/
