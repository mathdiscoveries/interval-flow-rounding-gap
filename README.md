# IntervalFlowRoundingGap (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the exact factor-`n` integrality gap of conserved minimax multi-scale rounding-error disaggregation on interval-flow accounting graphs, the constructive contracted-MST upper bound with `delta_max` slack and 5-edge unicyclic integer-vs-tree separation, exact sharpness and nonlinear conserved lower bound on `C_{n+1}`, the full-year conservation price dichotomy, cut-edge collapse and exact semiannual relief, symbolic worst-case greedy-prefix suboptimality ratios, exact half-open round-half-up integer cycle consistency, totally unimodular non-negative integer consistency, and multi-scale tolerance-graph drift and greedy clique cluster characterization.

Companion write-up and archive: <https://mathdiscoveries.org/results/interval-flow-rounding-gap>.

## Compared Declarations (12 of 12 Results Exact: 9 Main Theorems, 3 Propositions)

All 12 declarations listed in `comparator.json` (claim IDs `C1`--`C12`, corresponding to nine main theorems and three foundational or applied propositions in the companion manuscript) are specified in `Challenge.lean` and proved in `IntervalFlowRoundingGap` (re-exported by `Solution.lean`):

1. `C1` / `IntervalFlowRoundingGap.unbiased_flow_correspondence_and_unconstrained_minimax` *(Proposition 3, Foundational; requires strictly positive edge half-widths `eps > 0`, excluding zero-width exact-report edges)*
2. `C2` / `IntervalFlowRoundingGap.chebyshev_radius_and_nonlinear_minimax` *(Proposition 4, Foundational; requires strictly positive edge half-widths `eps > 0`, excluding zero-width exact-report edges)*
3. `C3` / `IntervalFlowRoundingGap.universal_lower_bounds_and_conserved_optima_existence` *(Theorem 5)*
4. `C4` / `IntervalFlowRoundingGap.contracted_mst_upper_bound_and_separation` *(Theorem 6, Main Theorem A)*
5. `C5` / `IntervalFlowRoundingGap.cycle_sharpness_and_nonlinear_conserved_bound` *(Theorem 8, Main Theorem B)*
6. `C6` / `IntervalFlowRoundingGap.price_of_conservation_dichotomy` *(Theorem 9)*
7. `C7` / `IntervalFlowRoundingGap.cut_edge_collapse_and_semiannual_relief` *(Theorem 10)*
8. `C8` / `IntervalFlowRoundingGap.greedy_prefix_suboptimality_and_incompleteness` *(Theorem 12)*
9. `C9` / `IntervalFlowRoundingGap.half_open_round_half_up_cycle_consistency` *(Theorem 14)*
10. `C10` / `IntervalFlowRoundingGap.nonneg_integer_consistency_and_sign_gate_failures` *(Theorem 15)*
11. `C11` / `IntervalFlowRoundingGap.multiscale_tolerance_transitivity_and_drift` *(Theorem 17)*
12. `C12` / `IntervalFlowRoundingGap.greedy_clique_partition_cluster_characterization` *(Proposition 18)*

*Numbering note:* Internal Lean source comments and docstrings retain early sequential result indices (such as `Theorem 7`, `Theorem 8`, `Theorem 10`, and `Theorem 11`) from before definitions and Remark 7 entered the shared manuscript environment counter. Because all `.lean` files are kept frozen after kernel verification, the numbered list above gives the canonical crosswalk from each Lean declaration to the manuscript environment numbers (`Proposition 3` through `Proposition 18`).

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 112 domain-model declarations and all 12 compared results (9 main theorems and 3 propositions).
- `Solution.lean`: Re-exports `IntervalFlowRoundingGap` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 12 compared declarations under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `IntervalFlowRoundingGap/Sanity.lean`: 24 named theorems: 6 affirmative and 6 negative definition test suites covering all 112 project-local definitions in `Challenge.lean`, plus 12 hypothesis-satisfiability (`_nonvacuous`) witnesses covering all 12 binder-bearing compared theorems.
- `IntervalFlowRoundingGap/Verify.lean` and `IntervalFlowRoundingGap/axioms.out`: `#print axioms` reports for 131 explicitly listed public theorems and lemmas (12 compared + 119 supporting library lemmas, excluding `Sanity.lean`).
- `IntervalFlowRoundingGap/receipt.json` and `IntervalFlowRoundingGap/fidelity.json`: Kernel-bound verification receipt and archived statement-fidelity assessment (`12 of 12` declarations exact, `0` blocking findings, `112 of 112` domain-model checks exact, `59 of 59` merged static/kernel footguns verified safe; `C1` and `C2` require strictly positive edge half-widths `eps > 0`, while `C3`, `C4`, and `C7` admit nonnegative `eps >= 0`).

## Build and Comparator Replay

```sh
lake build IntervalFlowRoundingGap Challenge Solution IntervalFlowRoundingGap.Sanity
lake env lean IntervalFlowRoundingGap/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key foundational and related works logged in the literature search (credited explicitly rather than presented as new):

- N. S. Bakhvalov, *On the optimality of linear methods for operator approximation in convex classes of functions*, USSR Computational Mathematics and Mathematical Physics 11(4) (1971), 244-249, `doi:10.1016/0041-5553(71)90017-6` (classical Smolyak-Bakhvalov optimal-recovery principle underlying linear vs nonlinear unconstrained minimax equivalence).
- S. Ostrovska and M. I. Ostrovskii, *On relations between transportation cost spaces and l_1*, Journal of Mathematical Analysis and Applications 491(2) (2020), 124338, `doi:10.1016/j.jmaa.2020.124338`, `arXiv:1910.03625` (characterizes weighted graph flow quotients by cycle space and shortest-path norms for single source-sink demands, underlying the single-period correspondence recalled in Proposition 3).
- R. Dechter, I. Meiri, and J. Pearl, *Temporal constraint networks*, Artificial Intelligence 49(1-3) (1991), 61-95, `doi:10.1016/0004-3702(91)90006-6` (Simple Temporal Network consistency via negative-cycle freedom and tight projection intervals via shortest directed paths, underlying Proposition 4 and reused in Theorems 14 and 15 after exact half-open round-half-up cell translation).
- R. Shamir, R. Sharan, and D. Tsur, *Cluster graph modification problems*, Discrete Applied Mathematics 144(1-2) (2004), 173-182, `doi:10.1016/j.dam.2004.01.007` (`P_3`-free characterization of cluster graphs, applied in Proposition 18 to priority-order dependence of greedy clique partitioning under `simBK`).
- T. Kobos, *Hyperplanes of finite-dimensional normed spaces with the maximal relative projection constant*, Bulletin of the Australian Mathematical Society 91(3) (2015), 447-463, `doi:10.1017/S0004972715000088` (equality structure of Bohnenblust's classical `2 - 2/n` upper bound on relative projection constants onto codimension-one subspaces, attained on the zero-sum hyperplane in `l_infty^n` and recovered as the `M -> 0+` limit in Theorem 9(2)).
- L. H. Cox, *A Constructive Procedure for Unbiased Controlled Rounding*, Journal of the American Statistical Association 82(398) (1987), 520-524, `doi:10.1080/01621459.1987.10478456` (controlled rounding of tabular data cells via network flows, distinct from conserved linear estimator matrix optimization).
- L. H. Cox and J. A. George, *Controlled rounding for tables with subtotals*, Annals of Operations Research 20(1) (1989), 141-157, `doi:10.1007/bf02216926` (network-flow controlled rounding of tables with subtotals, distinct from fixed conserved estimator-matrix minimax bounds).
- F. T. Denton, *Adjustment of Monthly or Quarterly Series to Annual Totals: An Approach Based on Quadratic Minimization*, Journal of the American Statistical Association 66(333) (1971), 99-102, `doi:10.1080/01621459.1971.10482227` (classical quadratic benchmarking to annual totals, distinct from worst-case rounding-error minimax disaggregation).
- S. L. Wickramasuriya, G. Athanasopoulos, and R. J. Hyndman, *Optimal Forecast Reconciliation for Hierarchical and Grouped Time Series Through Trace Minimization*, Journal of the American Statistical Association 114(526) (2019), 804-819, `doi:10.1080/01621459.2018.1448825` (L2 covariance-trace MinT forecast reconciliation).
- B. Zhang, Y. Kang, A. Panagiotelis, and F. Li, *Optimal reconciliation with immutable forecasts*, European Journal of Operational Research 308(2) (2023), 650-660, `doi:10.1016/j.ejor.2022.11.035` (L2 forecast reconciliation with frozen aggregate totals).
- T. Nahrendorf, S. Minner, H. Binder, and R. Zinck, *Automobile demand forecasting: Spatiotemporal and hierarchical modeling, life cycle dynamics, and user-generated online information* (2025), `arXiv:2511.17275` (mixed-integer linear programming reconciliation for integer demand forecasts).
- N. S. Narayanaswamy and G. Ramakrishna, *On Minimum Average Stretch Spanning Trees in Polygonal 2-trees* (2014), `arXiv:1401.0432` (minimum average stretch spanning trees in unweighted graphs, distinct from conserved minimax disaggregation).
- D. Eppstein, J. M. McCarthy, and B. E. Parrish, *Rooted Cycle Bases* (2015), `arXiv:1504.04931` (cycle bases sharing a root edge, distinct from the contracted-MST minimax upper bound).
- A. Kolla, Y. Makarychev, A. Saberi, and S.-H. Teng, *Subgraph sparsification and nearly optimal ultrasparsifiers*, STOC (2010), 57-66, `doi:10.1145/1806689.1806699` (low-stretch spanning trees for spectral sparsifiers).
- A. L. Konstantinidis and C. Papadopoulos, *Cluster deletion on interval graphs and split related graphs*, Algorithmica 83(7) (2021), 2018-2046, `doi:10.1007/s00453-021-00817-8` (`P_3`-free cluster-graph background).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
- **Tomasz Kobos**, *"Hyperplanes of finite-dimensional normed spaces with the maximal relative projection constant"* ([arXiv:1411.6214](https://arxiv.org/abs/1411.6214))
- **Athanasios L. Konstantinidis, Charis Papadopoulos**, *"Cluster deletion on interval graphs and split related graphs"* ([arXiv:1904.09470](https://arxiv.org/abs/1904.09470))
- **Bohan Zhang, Yanfei Kang, Anastasios Panagiotelis, Feng Li**, *"Optimal reconciliation with immutable forecasts"* ([arXiv:2204.09231](https://arxiv.org/abs/2204.09231))
- Andrea Micheli, "An Efficient Incremental Simple Temporal Network Data Structure for Temporal Planning" ([arXiv:2212.07226](https://arxiv.org/abs/2212.07226)).
- Bohan Zhang, Anastasios Panagiotelis, Yanfei Kang, "Discrete forecast reconciliation" ([arXiv:2305.18809](https://arxiv.org/abs/2305.18809)).
- Yixin Cao, Ying Xu, "Cluster Deletion is as Hard to Approximate as Vertex Cover" ([arXiv:2608.04883](https://arxiv.org/abs/2608.04883)).
- Benjamin Doerr, Tobias Friedrich, Christian Klein, Ralf Osbild, "Unbiased Matrix Rounding" ([arXiv:cs/0604068](https://arxiv.org/abs/cs/0604068)).
