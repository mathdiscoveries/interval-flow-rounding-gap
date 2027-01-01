# Cited works read in full (`IntervalFlowRoundingGap`)

| Key | Citation | URL / Access | Read depth | Supported claim |
|---|---|---|---|---|
| `ostrovska2020` | Sofiya Ostrovska and Mikhail I. Ostrovskii, "On relations between transportation cost spaces and l_1", `arXiv:1910.03625v2` (22 June 2020); published in Journal of Mathematical Analysis and Applications 491(2) (2020), 124338, `doi:10.1016/j.jmaa.2020.124338`. | https://arxiv.org/pdf/1910.03625v2 | Full text read (arXiv version 2, pp. 1–16). | Theorem 3.1 (p. 13): the transportation cost space of a finite metric space is weighted $\ell_1$ on the edges of the complete graph modulo the cycle space. Adapted in C1. |
| `dechter1991` | Rina Dechter, Itay Meiri and Judea Pearl, "Temporal constraint networks", Artificial Intelligence 49(1-3) (1991), 61-95, `doi:10.1016/0004-3702(91)90006-6`. | https://ftp.cs.ucla.edu/pub/stat_ser/r113-L-reprint.pdf | Full text read (reprint of the journal pages, pp. 61–95). | Theorem 3.1 (p. 69): a Simple Temporal Problem is consistent iff its distance graph has no negative cycle. Corollaries 3.4 and 3.5 (p. 71): the exact feasible intervals from shortest-path lengths. Adapted in C2, C9 and C10. |
| `shamir2004` | Ron Shamir, Roded Sharan and Dekel Tsur, "Cluster graph modification problems", Discrete Applied Mathematics 144(1-2) (2004), 173-182, `doi:10.1016/j.dam.2004.01.007`. | https://www.cs.bgu.ac.il/~dekelts/publications/cmod.pdf | Full text read (authors' version of December 2002, pp. 1–13). | Section 1 (p. 2): a graph is a cluster graph iff it has no induced path of two edges, used there as a known fact without proof. Adapted in C12. |
| `bakhvalov1971` | N. S. Bakhvalov, "On the optimality of linear methods for operator approximation in convex classes of functions", USSR Computational Mathematics and Mathematical Physics 11(4) (1971), 244-249, `doi:10.1016/0041-5553(71)90017-6`; Russian original in Zh. Vychisl. Mat. Mat. Fiz. 11(4) (1971), 1014-1018. | https://www.mathnet.ru/eng/zvmmf6826 | Full text read (Russian original, pp. 1014–1018). | The unnumbered Lemma (p. 1016), with a proof reproduced from Smolyak's 1965 dissertation: for a linear functional on a centrally symmetric convex class, under a closedness assumption, some linear method is optimal among all methods using the same data. Corollary 2 (p. 1017): an optimal method has its largest error at an element whose data are all zero. Theorem 1 (p. 1017): among the optimal ways to approximate an operator $L(b, f)$ at fixed $a_1, \dots, a_N$ there is a linear one. Adapted in C2. |

The published versions of `ostrovska2020` and `shamir2004` and the English translation of `bakhvalov1971` were not opened.

```json
{"standard": "cited-places v1", "places": [
  {"key": "ostrovska2020", "place": "Theorem 3.1",
   "opened": "https://arxiv.org/pdf/1910.03625v2",
   "edition": "arXiv:1910.03625v2 (22 June 2020), p. 13",
   "words": "Theorem 3.1. TC(M) = ℓ1,d /Z."},
  {"key": "dechter1991", "place": "Theorem 3.1",
   "opened": "https://ftp.cs.ucla.edu/pub/stat_ser/r113-L-reprint.pdf",
   "edition": "Reprint of Artificial Intelligence 49 (1991), p. 69",
   "words": "Theorem 3.1 (Shostak [42], Liao and Wong [30], Leiserson and Saxe [29]). A given STP, T, is consistent if and only if its distance graph, G_d, has no negative cycles."},
  {"key": "dechter1991", "place": "Corollary 3.4",
   "opened": "https://ftp.cs.ucla.edu/pub/stat_ser/r113-L-reprint.pdf",
   "edition": "Reprint of Artificial Intelligence 49 (1991), p. 71",
   "words": "Corollary 3.4. Let G_d be the distance graph of a consistent STP. The set of feasible values for variable X_i is [-d_i0, d_0i]."},
  {"key": "dechter1991", "place": "Corollary 3.5",
   "opened": "https://ftp.cs.ucla.edu/pub/stat_ser/r113-L-reprint.pdf",
   "edition": "Reprint of Artificial Intelligence 49 (1991), p. 71",
   "words": "Corollary 3.5. Given a consistent STP, T, the equivalent STP, M, defined by ... is the minimal network representation of T."},
  {"key": "shamir2004", "place": "Section 1",
   "opened": "https://www.cs.bgu.ac.il/~dekelts/publications/cmod.pdf",
   "edition": "Authors' version of December 2002, p. 2",
   "words": "1 Introduction ... Since a graph is a cluster graph if and only if it is P2-free (i.e., it does not contain an induced path of two edges)"},
  {"key": "bakhvalov1971", "place": "Corollary 2",
   "opened": "https://www.mathnet.ru/eng/zvmmf6826",
   "edition": "Russian original, Zh. Vychisl. Mat. Mat. Fiz. 11(4) (1971), p. 1017",
   "words": "Следствие 2. Среди функций, на которых оптимальный для данного набора функционалов метод вычисления L(f) имеет наибольшую погрешность, имеется удовлетворяющая условиям l(a1, f) = ... = l(aN, f) = 0."},
  {"key": "bakhvalov1971", "place": "Theorem 1",
   "opened": "https://www.mathnet.ru/eng/zvmmf6826",
   "edition": "Russian original, Zh. Vychisl. Mat. Mat. Fiz. 11(4) (1971), p. 1017",
   "words": "Теорема 1. Среди оптимальных способов аппроксимации оператора L(b, f) при фиксированных a1, ..., aN есть линейный."}]}
```
