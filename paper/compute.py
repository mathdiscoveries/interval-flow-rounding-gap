"""Hermetic numerical checks for interval-flow rounding disaggregation.

The numerical checks use integers and Fraction. Decimal rendering uses
finite precision.
Nothing here reads the manuscript, paper metadata, or claim bindings.
"""

# Standard Library
from decimal import Decimal
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from decimal import localcontext
from fractions import Fraction as Fr
import itertools
import math

# First Party
from ouropen_emit import Emitter

QUANT4 = Decimal('0.0001')
CYCLE_N_MAX = 8
EXHAUSTIVE_N_MAX = 4
RHU_U_MAX = 40
RHU_X_BOUND = 100
DRIFT_U_EXHAUSTIVE = 64
CLUSTER_V_MAX = 4
WITNESS_LINES = 9


def dec4(x: Fr, rounding: str) -> Decimal:
    """Divide at precision 40, then round that Decimal to four places."""
    with localcontext() as ctx:
        ctx.prec = 40
        val = Decimal(x.numerator) / Decimal(x.denominator)
        return val.quantize(QUANT4, rounding=rounding)


def fmt_int(n: int) -> str:
    """Format an integer with LaTeX comma grouping for >= 5 digits."""
    sign = '-' if n < 0 else ''
    s = str(abs(n))
    if len(s) <= 4:
        return sign + s
    groups = []
    while s:
        groups.append(s[-3:])
        s = s[:-3]
    return sign + '{,}'.join(reversed(groups))


def fmt_fr(x: Fr) -> str:
    """Format an exact Fraction cleanly for LaTeX tables and prose."""
    if x.denominator == 1:
        return fmt_int(x.numerator)
    return f'{fmt_int(x.numerator)}/{fmt_int(x.denominator)}'


def is_connected(n: int, edges) -> bool:
    """Check undirected connectivity on {0, ..., n}."""
    adj = {v: [] for v in range(n + 1)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n + 1


def undir_dists(n: int, wmap: dict) -> dict:
    """Undirected distances for these bounded cases, with 10**30 as infinity."""
    inf = Fr(10**30)
    dist = {(u, v): (Fr(0) if u == v else inf)
            for u in range(n + 1) for v in range(n + 1)}
    for (u, v), w in wmap.items():
        if w < dist[(u, v)]:
            dist[(u, v)] = w
            dist[(v, u)] = w
    for k in range(n + 1):
        for i in range(n + 1):
            for j in range(n + 1):
                cand = dist[(i, k)] + dist[(k, j)]
                if cand < dist[(i, j)]:
                    dist[(i, j)] = cand
    return dist


def contracted_dists(n: int, edges, wmap: dict) -> dict:
    """Quotient distances for these bounded cases, with 10**30 as infinity."""
    def pi(v: int) -> int:
        return 0 if v == n else v

    inf = Fr(10**30)
    dist = {(u, v): (Fr(0) if u == v else inf)
            for u in range(n) for v in range(n)}
    for e in edges:
        if e == (0, n):
            continue
        u, v = pi(e[0]), pi(e[1])
        w = wmap[e]
        if w < dist[(u, v)]:
            dist[(u, v)] = w
            dist[(v, u)] = w
    for k in range(n):
        for i in range(n):
            for j in range(n):
                cand = dist[(i, k)] + dist[(k, j)]
                if cand < dist[(i, j)]:
                    dist[(i, j)] = cand
    return dist


def contracted_mst(n: int, edges, wmap: dict):
    """Exact Kruskal MST weight and edge list on G' = G / {0, n}."""
    def pi(v: int) -> int:
        return 0 if v == n else v

    parent = {v: v for v in range(n)}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    items = [(wmap[e], pi(e[0]), pi(e[1]), e) for e in edges if e != (0, n)]
    items.sort(key=lambda t: (t[0], t[3]))
    total = Fr(0)
    chosen = []
    for w, u, v, orig in items:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            total += w
            chosen.append(orig)
    return total, chosen


def tree_cost_exact(n: int, tree_edges, wmap: dict) -> Fr:
    """Exact max_r sum_{e in P_r(T)} eps_e for an FY spanning tree T."""
    adj = {v: [] for v in range(n + 1)}
    for u, v in tree_edges:
        adj[u].append((v, (u, v)))
        adj[v].append((u, (u, v)))
    mx = Fr(0)
    for r in range(n):
        par = {r: None}
        queue = [r]
        while queue:
            u = queue.pop(0)
            if u == r + 1:
                break
            for w, e in adj[u]:
                if w not in par:
                    par[w] = (u, e)
                    queue.append(w)
        cost = Fr(0)
        cur = r + 1
        while par[cur] is not None:
            u, e = par[cur]
            cost += wmap[e]
            cur = u
        if cost > mx:
            mx = cost
    return mx


def enumerate_fy_trees(n: int, edges, wmap: dict):
    """Enumerate all spanning trees in T_FY(G) and their exact costs."""
    fy = (0, n)
    others = [e for e in edges if e != fy]
    out = []
    for comb in itertools.combinations(others, n - 1):
        tree = list(comb) + [fy]
        if is_connected(n, tree):
            out.append((tree, tree_cost_exact(n, tree, wmap)))
    return out


def floyd_warshall_exact(num_nodes: int, arcs):
    """Flag negative cycles in these bounded cases, using 10**30 as infinity.

    Without negative cycles, also return directed distances.
    """
    inf = Fr(10**30)
    dist = {(u, v): (Fr(0) if u == v else inf)
            for u in range(num_nodes) for v in range(num_nodes)}
    for u, v, w in arcs:
        if w < dist[(u, v)]:
            dist[(u, v)] = w
    for k in range(num_nodes):
        for i in range(num_nodes):
            for j in range(num_nodes):
                if dist[(i, k)] == inf or dist[(k, j)] == inf:
                    continue
                cand = dist[(i, k)] + dist[(k, j)]
                if cand < dist[(i, j)]:
                    dist[(i, j)] = cand
    has_neg = any(dist[(u, u)] < 0 for u in range(num_nodes))
    return has_neg, dist


def bellman_ford_has_neg_cycle(num_nodes: int, arcs) -> bool:
    """Exact textbook Bellman-Ford negative directed cycle detector."""
    dist = [Fr(0)] * num_nodes
    for step in range(num_nodes):
        updated = False
        for u, v, w in arcs:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                updated = True
        if not updated:
            return False
        if step == num_nodes - 1:
            return True
    return False


def greedy_prefix_terms(n: int, idx: int, edge_set: set):
    """Exact implementation of the greedy cumulative-prefix operator."""
    def cum(pos: int):
        if pos < 0:
            return []
        if (0, pos + 1) in edge_set:
            return [(0, pos + 1)]
        if pos > 0 and (pos, pos + 1) in edge_set:
            prior_sub = cum(pos - 1)
            if prior_sub is not None:
                return prior_sub + [(pos, pos + 1)]
        return None

    prior = cum(idx - 1)
    if prior is None:
        return None
    for last in range(idx, n):
        if (0, last + 1) not in edge_set:
            continue
        after = [(k, k + 1) for k in range(idx + 1, last + 1)]
        if all(e in edge_set for e in after):
            return [(0, last + 1)] + prior + after
    return None


def round_half_up(u: int, x: int) -> int:
    """Exact integer round-half-up (ties toward +infty)."""
    return u * ((x + (u // 2)) // u)


def inferred_scale(v: int, B: int, K: int) -> int:
    """Largest B^k (0 <= k <= K) dividing integer v."""
    best = 1
    for k in range(1, K + 1):
        u = B**k
        if v % u == 0:
            best = u
    return best


def sim_bk(a: int, b: int, B: int, K: int) -> bool:
    """Exact multi-scale tolerance relation ~_{B, K} on Z."""
    u = max(inferred_scale(a, B, K), inferred_scale(b, B, K))
    return (2 * a + u) // (2 * u) == (2 * b + u) // (2 * u)


def greedy_clique_partition(adj, order):
    """Unordered greedy clique partition for a priority ordering."""
    blocks = []
    for t in order:
        placed = False
        for block in blocks:
            if all(adj[t][v] for v in block):
                block.append(t)
                placed = True
                break
        if not placed:
            blocks.append([t])
    return frozenset(frozenset(b) for b in blocks)


def is_cluster_graph(n: int, adj) -> bool:
    """P_3-free cluster graph check on Fin n."""
    for a in range(n):
        for b in range(n):
            if not adj[a][b]:
                continue
            for c in range(n):
                if c != a and adj[b][c] and not adj[a][c]:
                    return False
    return True


def det_exact(mat) -> Fr:
    """Exact rational determinant by bare-hands Gaussian elimination."""
    m = len(mat)
    if m == 0:
        return Fr(1)
    A = [[Fr(x) for x in row] for row in mat]
    sign = Fr(1)
    det = Fr(1)
    for col in range(m):
        piv = None
        for r in range(col, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, m):
            fac = A[r][col] / pv
            for c in range(col, m):
                A[r][c] -= fac * A[col][c]
    return sign * det


def witness():
    """Compute and return the four results of the Section 1 snippet."""
    w = [1, 2, 5, 1, 1]
    A = [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]]
    Z = [[0, 0, 1, -1, 0], [0, 0, 0, 1, -1], [-1, 1, 0, 0, 0], [1, -1, 0, 0, 1]]
    ok_id = all(sum(Z[r][e] * A[e][k] for e in range(5)) == (r == k)
                for r in range(4) for k in range(4))
    ok_fy = [sum(Z[r][e] for r in range(4)) for e in range(5)] == [0, 0, 1, 0, 0]
    c_int = max(sum(w[e] * abs(Z[r][e]) for e in range(5)) for r in range(4))
    gap4 = Fr(4 * (1000 + 3), 1000 + 6)
    return ok_id, ok_fy, c_int, gap4


def check_theorems_1_to_5(e: Emitter) -> None:
    """C1–C6 examples, small graph sweeps and cycle table."""
    # Section 1 witness box
    ok_id, ok_fy, c_int, gap4 = witness()
    e.check('witness_unbiased', ok_id)
    e.check('witness_conserved', ok_fy)
    e.check('witness_opt_int', c_int == 6)
    e.check('witness_gap4', gap4 == Fr(2006, 503))
    e.emit('witness_lines', WITNESS_LINES,
           note='input_param: lines in the Section 1 witness box')
    e.emit('witness_c_int', c_int, note='5-edge integer estimator cost')
    e.emit('witness_gap4', gap4, note='C_5 gap at M=1000')
    e.emit('witness_gap4_lo', dec4(gap4, ROUND_FLOOR),
           tex=str(dec4(gap4, ROUND_FLOOR)),
           note='2006/503 rounded down to four decimals')
    e.emit('witness_gap4_hi', dec4(gap4, ROUND_CEILING),
           tex=str(dec4(gap4, ROUND_CEILING)),
           note='2006/503 rounded up to four decimals')

    # C1–C2 Chebyshev check on 7-edge quarterly graph
    edges_t2 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 2), (2, 4), (0, 4)]
    w_t2 = {(0, 1): Fr(3), (1, 2): Fr(2), (2, 3): Fr(4),
            (3, 4): Fr(3), (0, 2): Fr(4), (2, 4): Fr(5), (0, 4): Fr(10)}
    du = undir_dists(4, w_t2)
    P_true = [Fr(0), Fr(10), Fr(30), Fr(60), Fr(100)]
    pert = {(0, 1): Fr(2), (1, 2): Fr(-1), (2, 3): Fr(3),
            (3, 4): Fr(-2), (0, 2): Fr(-3), (2, 4): Fr(4), (0, 4): Fr(-7)}
    y_t2 = {ed: (P_true[ed[1]] - P_true[ed[0]]) + pert[ed] for ed in edges_t2}
    arcs_y = ([(i, j, w_t2[(i, j)] + y_t2[(i, j)]) for (i, j) in edges_t2] +
              [(j, i, w_t2[(i, j)] - y_t2[(i, j)]) for (i, j) in edges_t2])
    has_neg, dp = floyd_warshall_exact(5, arcs_y)
    e.check('t2_consistent', not has_neg)
    for r in range(1, 5):
        rad = (dp[(r - 1, r)] + dp[(r, r - 1)]) / 2
        e.check(f't2_radius_r{r}', rad <= du[(r - 1, r)])
    arcs_0 = ([(i, j, w_t2[(i, j)]) for (i, j) in edges_t2] +
              [(j, i, w_t2[(i, j)]) for (i, j) in edges_t2])
    has_neg0, dp0 = floyd_warshall_exact(5, arcs_0)
    e.check('t2_zero_consistent', not has_neg0)
    for r in range(1, 5):
        rad0 = (dp0[(r - 1, r)] + dp0[(r, r - 1)]) / 2
        e.check(f't2_zero_eq_r{r}', rad0 == du[(r - 1, r)])

    # Chebyshev midpoints on C_3 need not sum to the full-year report:
    # unit atomic weights, full-year weight 5, y_1 = y_2 = 0, y_FY = 1.
    edges_c3 = [(0, 1), (1, 2), (0, 2)]
    w_c3 = {(0, 1): Fr(1), (1, 2): Fr(1), (0, 2): Fr(5)}
    y_c3 = {(0, 1): Fr(0), (1, 2): Fr(0), (0, 2): Fr(1)}
    arcs_c3 = ([(i, j, w_c3[(i, j)] + y_c3[(i, j)]) for (i, j) in edges_c3] +
               [(j, i, w_c3[(i, j)] - y_c3[(i, j)]) for (i, j) in edges_c3])
    has_neg_c3, dp_c3 = floyd_warshall_exact(3, arcs_c3)
    e.check('t2_c3_consistent', not has_neg_c3)
    mids_c3 = []
    for r in (1, 2):
        lo, hi = -dp_c3[(r, r - 1)], dp_c3[(r - 1, r)]
        mids_c3.append((lo + hi) / 2)
        e.check(f't2_c3_interval_r{r}', (lo, hi) == (Fr(-1), Fr(1)))
        e.check(f't2_c3_midpoint_r{r}', mids_c3[-1] == 0)
    e.check('t2_c3_sum_not_fy',
            sum(mids_c3) == 0 and y_c3[(0, 2)] == 1
            and sum(mids_c3) != y_c3[(0, 2)])

    # Non-optimal triangle remark checking per-alpha quantifier (C4, part 2)
    tri_edges = [(0, 1), (1, 2), (0, 2)]
    tri_w = {ed: Fr(1) for ed in tri_edges}
    w_tp_tri, _ = contracted_mst(2, tri_edges, tri_w)
    cd_tri = contracted_dists(2, tri_edges, tri_w)
    dmax_tri = max(cd_tri[(0, 1)], cd_tri[(1, 0)])
    bad_rows = [[-1, -2, 2], [1, 2, -1]]
    bad_costs = [Fr(sum(abs(x) for x in row)) for row in bad_rows]
    e.check('t4_tri_wt', tri_w[(0, 2)] + w_tp_tri == Fr(2))
    e.check('t4_tri_per_alpha',
            Fr(2) <= sum(bad_costs) - dmax_tri <= 2 * max(bad_costs) - dmax_tri)
    e.check('t4_tri_opt', Fr(2) == 2 * Fr(3, 2) - dmax_tri)

    # C3–C4 distance and tree inequalities on all connected simple span graphs
    # for n = 2, 3, 4 with three deterministic weight profiles.
    total_conn_graphs = 0
    total_mst_trials = 0
    for n in range(2, EXHAUSTIVE_N_MAX + 1):
        all_e = [(i, j) for i in range(n) for j in range(i + 1, n + 1)]
        others = [ed for ed in all_e if ed != (0, n)]
        conn_count = 0
        for mask in range(1 << len(others)):
            edges = [(0, n)] + [others[k] for k in range(len(others))
                                if (mask >> k) & 1]
            if not is_connected(n, edges):
                continue
            conn_count += 1
            for prof in range(3):
                if prof == 0:
                    wmap = {ed: Fr(1) for ed in edges}
                elif prof == 1:
                    wmap = {ed: (Fr(10) if ed == (0, n) else Fr(ed[1] - ed[0]))
                            for ed in edges}
                else:
                    wmap = {ed: (Fr(100) if ed == (0, n)
                                 else Fr(1 + (ed[0] * 3 + ed[1]) % 5))
                            for ed in edges}
                w_tp, tp_edges = contracted_mst(n, edges, wmap)
                cd = contracted_dists(n, edges, wmap)
                ds = [cd[(r, 0 if r + 1 == n else r + 1)] for r in range(n)]
                dmax = max(ds)
                davg = sum(ds) / n
                lifted = tp_edges + [(0, n)]
                tc = tree_cost_exact(n, lifted, wmap)
                lb_avg = (wmap[(0, n)] + sum(ds)) / n
                total_mst_trials += 1
                ok = (
                    is_connected(n, lifted)
                    and dmax >= davg > 0
                    and w_tp <= sum(ds) - dmax <= Fr(n - 1, n) * sum(ds)
                    and tc <= wmap[(0, n)] + w_tp <= n * lb_avg - dmax
                    and wmap[(0, n)] + w_tp < n * lb_avg
                )
                if not ok:
                    e.check(f't4_exh_n{n}_m{mask}_p{prof}', False)
        total_conn_graphs += conn_count
        e.emit(f'conn_graphs_n{n}', conn_count,
               note=f'connected simple span graphs on n={n}')
    e.check('t4_exhaustive_all', total_mst_trials == 3 * total_conn_graphs)
    e.emit('t4_total_conn', total_conn_graphs,
           note='total connected simple span graphs across n=2..4')
    e.emit('t4_total_trials', total_mst_trials,
           note='total exact contracted-MST checks across n=2..4')

    # C4, part 4, 5-edge unicyclic separation OPT_int = 6 < 7 = OPT_tree
    u_edges = [(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)]
    u_w = {(0, 2): Fr(1), (0, 3): Fr(2), (0, 4): Fr(5),
           (1, 4): Fr(1), (2, 4): Fr(1)}
    u_trees = enumerate_fy_trees(4, u_edges, u_w)
    u_tree_costs = sorted(cost for _, cost in u_trees)
    e.check('u5_tree_count', len(u_trees) == 2)
    e.check('u5_tree_costs', u_tree_costs == [Fr(7), Fr(8)])
    e.emit('u5_tree_count', len(u_trees), note='FY trees in 5-edge graph')
    e.emit('u5_opt_tree', int(u_tree_costs[0]), note='OPT_tree on 5-edge graph')
    e.emit('u5_alt_tree', int(u_tree_costs[1]), note='second FY tree cost')
    # Exhaustive integer search at cap 5 and cap 6
    A_u = [[1 if i <= k < j else 0 for k in range(4)] for (i, j) in u_edges]
    u_weights = [int(u_w[ed]) for ed in u_edges]
    rows_cap = {5: [[] for _ in range(4)], 6: [[] for _ in range(4)]}
    for cap in (5, 6):
        ranges = [range(-(cap // w), (cap // w) + 1) for w in u_weights]
        for vec in itertools.product(*ranges):
            cost = sum(u_weights[i] * abs(vec[i]) for i in range(5))
            if cost > cap:
                continue
            prod = [sum(vec[i] * A_u[i][k] for i in range(5)) for k in range(4)]
            for r in range(4):
                if prod == [1 if k == r else 0 for k in range(4)]:
                    rows_cap[cap][r].append(vec)
    sol_5 = 0
    for tup in itertools.product(*rows_cap[5]):
        if [sum(tup[r][i] for r in range(4)) for i in range(5)] == [0, 0, 1, 0, 0]:
            sol_5 += 1
    sol_6 = 0
    for tup in itertools.product(*rows_cap[6]):
        if [sum(tup[r][i] for r in range(4)) for i in range(5)] == [0, 0, 1, 0, 0]:
            sol_6 += 1
    e.check('u5_zero_at_5', sol_5 == 0)
    e.check('u5_unique_at_6', sol_6 == 1)
    u5_opt_int = min(cap for cap, cnt in ((5, sol_5), (6, sol_6)) if cnt > 0)
    e.emit('u5_opt_int', u5_opt_int, note='OPT_int on 5-edge graph')
    e.emit('u5_sol6_count', sol_6,
           note='unbiased conserved integer tuples at cap 6')
    # Also verify contracted MST on 5-edge graph
    u_wtp, _ = contracted_mst(4, u_edges, u_w)
    e.check('u5_mst_wt', u_wtp == Fr(4))

    # C5–C6, C_{n+1} table for n = 2..8 at M = 1000
    M_bench = Fr(1000)
    cycle_rows = []
    for n in range(2, CYCLE_N_MAX + 1):
        c_edges = [(r, r + 1) for r in range(n)] + [(0, n)]
        c_w = {ed: (M_bench if ed == (0, n) else Fr(1)) for ed in c_edges}
        c_trees = enumerate_fy_trees(n, c_edges, c_w)
        opt_t = min(cost for _, cost in c_trees)
        opt_i = M_bench + n - 1
        opt_f = (M_bench + 2 * (n - 1)) / n
        gap = opt_i / opt_f
        price = opt_f / Fr(1)
        e.check(f'c{n + 1}_tree_count', len(c_trees) == n)
        e.check(f'c{n + 1}_opt_tree', opt_t == opt_i)
        # Verify equal-split matrix
        A_c = [[1 if i <= k < j else 0 for k in range(n)] for (i, j) in c_edges]
        Z_c = [[(Fr(1, n) if j == n else (1 - Fr(1, n) if j == r else -Fr(1, n)))
                for j in range(n + 1)] for r in range(n)]
        for r in range(n):
            for k in range(n):
                e.check(f'c{n + 1}_unb_{r}_{k}',
                        sum(Z_c[r][j] * A_c[j][k] for j in range(n + 1)) == (r == k))
            cost_r = sum(c_w[c_edges[j]] * abs(Z_c[r][j]) for j in range(n + 1))
            e.check(f'c{n + 1}_cost_{r}', cost_r == opt_f)
        for j in range(n + 1):
            e.check(f'c{n + 1}_cons_{j}',
                    sum(Z_c[r][j] for r in range(n)) == (1 if j == n else 0))
        # Verify nonlinear adversary y* = (0,...,0, M + n - 2)
        y_fy = M_bench + n - 2
        for r in range(n):
            q_r = [Fr(-1) if s == r else Fr(1) for s in range(n)]
            e.check(f'c{n + 1}_nl_{r}',
                    all(abs(q_r[s]) <= 1 for s in range(n))
                    and abs(sum(q_r) - y_fy) == M_bench)
        # Zero-atomic exact attainment = n
        e.check(f'c{n + 1}_zero_atom', M_bench / (M_bench / n) == Fr(n))
        cycle_rows.append(
            f'{n} & ${fmt_fr(opt_i)}$ & ${fmt_fr(opt_f)}$ & '
            f'${fmt_fr(gap)}$ & ${dec4(gap, ROUND_FLOOR)}$ & '
            f'${dec4(gap, ROUND_CEILING)}$ & ${fmt_fr(price)}$ \\\\'
        )
    e.emit_table('cycle_gap_rows', '\n'.join(cycle_rows))
    e.emit('cycle_n_max', CYCLE_N_MAX,
           note='input_param: maximum period count n in C_{n+1} table')
    e.emit('c5_M', int(M_bench),
           note='input_param: benchmark full-year weight M on C_{n+1}')
    e.emit('c5_opt_int', int(M_bench + 3), note='OPT_int on C_5 at M=1000')
    c5_of = (M_bench + 6) / 4
    e.emit('c5_opt_frac', c5_of, note='OPT_frac on C_5 at M=1000')
    with localcontext() as ctx:
        ctx.prec = 20
        c5_dec = (Decimal(c5_of.numerator) / Decimal(c5_of.denominator)).normalize()
    e.emit('c5_price_dec', c5_dec, note='exact decimal for OPT_frac on C_5')
    e.emit('c5_limit_m0', Fr(2) - Fr(2, 4), note='2 - 2/n at n=4')


def check_theorem_7(e: Emitter) -> None:
    """C7 quarterly bridge example and semiannual relief certificate."""
    base_e = [(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (0, 4)]
    base_w = {ed: (Fr(500000) if ed in {(0, 3), (0, 4)} else Fr(500))
              for ed in base_e}
    base_d = undir_dists(4, base_w)
    base_opt_free = max(base_d[(r, r + 1)] for r in range(4))
    base_trees = enumerate_fy_trees(4, base_e, base_w)
    base_opt_tree = min(cost for _, cost in base_trees)
    base_greedy_terms = greedy_prefix_terms(4, 3, set(base_e))
    base_greedy_err = sum(base_w[ed] for ed in base_greedy_terms)
    e.check('t7_base_deg4', sum(1 for ed in base_e if ed[1] == 4) == 1)
    e.check('t7_base_trees', len(base_trees) == 8)
    e.check('t7_base_opt_free', base_opt_free == Fr(501000))
    e.check('t7_base_opt_tree', base_opt_tree == Fr(501000))
    e.check('t7_base_greedy', base_greedy_err == Fr(1000000))

    rel_e = base_e + [(2, 4)]
    rel_w = dict(base_w)
    rel_w[(2, 4)] = Fr(500)
    rel_d = undir_dists(4, rel_w)
    rel_opt_free = max(rel_d[(r, r + 1)] for r in range(4))
    rel_trees = enumerate_fy_trees(4, rel_e, rel_w)
    rel_opt_tree = min(cost for _, cost in rel_trees)
    e.check('t7_rel_trees', len(rel_trees) == 12)
    e.check('t7_rel_opt_free', rel_opt_free == Fr(1000))
    e.check('t7_rel_opt_tree', rel_opt_tree == Fr(501000))

    # Exact rational primal-dual certificate for OPT_frac = 50,450,800 / 401
    eps_vec = [rel_w[ed] for ed in rel_e]
    A = [[1 if i <= k < j else 0 for k in range(4)] for (i, j) in rel_e]
    Z_num = [
        [1504502, -502503, 0, 0, 0, 502503, -502503],
        [-502503, 1504502, 0, 0, 0, 502503, -502503],
        [-501501, -501501, 2007005, 0, 0, 501501, -501501],
        [-500498, -500498, -2007005, 0, 0, 500498, 1506507],
    ]
    Z_den = 2007005
    Z = [[Fr(v, Z_den) for v in row] for row in Z_num]
    target = Fr(50450800, 401)
    for r in range(4):
        for k in range(4):
            e.check(f't7_ZA_{r}_{k}',
                    sum(Z[r][idx] * A[idx][k] for idx in range(7)) == (r == k))
        row_cost = sum(eps_vec[idx] * abs(Z[r][idx]) for idx in range(7))
        e.check(f't7_primal_cost_{r}', row_cost == target)
    for idx in range(7):
        e.check(f't7_cons_{idx}',
                sum(Z[r][idx] for r in range(4)) == (1 if idx == 5 else 0))

    lam = [Fr(v, 4010) for v in (1003, 1003, 1001, 1003)]
    e.check('t7_lam_simplex', all(x >= 0 for x in lam) and sum(lam) == 1)
    h = [Fr(v, 401) for v in (0, 0, 0, 50150, 0, 50200150, 0)]
    P_num = [
        [50150, -50150, -50150, 0],
        [-50150, 50150, -50150, 0],
        [-50050, -50050, 50050, -100100],
        [-50150, -50150, -50150, 100300],
    ]
    P = [[Fr(v, 401) for v in row] for row in P_num]
    for r in range(4):
        for idx in range(7):
            pat = sum(P[r][k] * A[idx][k] for k in range(4))
            e.check(f't7_dual_{r}_{idx}', abs(pat + h[idx]) <= lam[r] * eps_vec[idx])
    dual_obj = sum(P[r][r] for r in range(4)) + h[5]
    e.check('t7_zero_duality_gap', dual_obj == target)

    relief_ratio = Fr(501000) / target
    e.check('t7_relief_ratio', relief_ratio == Fr(1004505, 252254))

    e.emit('t7_fine_eps', int(base_w[(0, 1)]),
           note='input_param: fine span half-width')
    e.emit('t7_coarse_eps', int(base_w[(0, 4)]),
           note='input_param: coarse span half-width')
    e.emit('t7_base_greedy', int(base_greedy_err), note='greedy Q_4 error on E_0')
    e.emit('t7_base_opt', int(base_opt_tree), note='collapsed optima on E_0')
    e.emit('t7_rel_opt_free', int(rel_opt_free), note='OPT_free on E_1')
    e.emit('t7_rel_opt_frac', target, note='exact OPT_frac on E_1')
    e.emit('t7_rel_opt_frac_lo', dec4(target, ROUND_FLOOR),
           tex=f'{dec4(target, ROUND_FLOOR):,}'.replace(',', '{,}'),
           note='50450800/401 rounded down to four decimals')
    e.emit('t7_rel_opt_frac_hi', dec4(target, ROUND_CEILING),
           tex=f'{dec4(target, ROUND_CEILING):,}'.replace(',', '{,}'),
           note='50450800/401 rounded up to four decimals')
    e.emit('t7_relief_ratio', relief_ratio, note='exact reduction factor')
    e.emit('t7_relief_ratio_lo', dec4(relief_ratio, ROUND_FLOOR),
           tex=str(dec4(relief_ratio, ROUND_FLOOR)),
           note='reduction factor rounded down to four decimals')
    e.emit('t7_relief_ratio_hi', dec4(relief_ratio, ROUND_CEILING),
           tex=str(dec4(relief_ratio, ROUND_CEILING)),
           note='reduction factor rounded up to four decimals')
    primal_den = math.lcm(*(x.denominator for row in Z for x in row))
    dual_den = target.denominator
    lam_den = math.lcm(*(x.denominator for x in lam))
    e.emit('t7_primal_den', primal_den, note='common denominator of primal Z')
    e.emit('t7_dual_den', dual_den, note='denominator of dual P and h')
    # Emit exact LaTeX rows for the primal-dual certificate matrices
    primal_rows = []
    for r, row in enumerate(Z, start=1):
        cells = ' & '.join(f'${fmt_int(int(v * primal_den))}$' for v in row)
        primal_rows.append(f'$r={r}$ & {cells} \\\\')
    e.emit_table('t7_primal_rows', '\n'.join(primal_rows))
    dual_rows = []
    for r, row in enumerate(P, start=1):
        cells = ' & '.join(f'${fmt_int(int(v * dual_den))}$' for v in row)
        lam_num = int(lam[r - 1] * lam_den)
        dual_rows.append(f'$r={r}$ & ${fmt_int(lam_num)}/{lam_den}$ & {cells} \\\\')
    e.emit_table('t7_dual_rows', '\n'.join(dual_rows))
    e.emit('t7_h_02', int(h[3] * dual_den), note='scaled h_{(0,2)} in dual certificate')
    e.emit('t7_h_04', int(h[5] * dual_den), note='scaled h_{(0,4)} in dual certificate')


def check_theorem_8(e: Emitter) -> None:
    """C8 prefix and suffix witnesses through eight periods, six ratios."""
    R_vals = [Fr(1), Fr(3, 2), Fr(2), Fr(7, 2), Fr(1000), Fr(1000000)]
    for n in range(3, CYCLE_N_MAX + 1):
        # Part 1: missing final period on prefix-quarter graph
        E1 = ([(0, j) for j in range(1, n - 2)] +
              [(0, n - 2), (n - 2, n - 1), (0, n - 1), (0, n)])
        e.check(f't8_p1_conn_n{n}', is_connected(n, E1))
        tf1 = greedy_prefix_terms(n, n - 1, set(E1))
        e.check(f't8_p1_terms_n{n}', set(tf1) == {(0, n), (0, n - 1)})
        for R in R_vals:
            w1 = ({ed: (R if ed == (0, n - 1) else Fr(1)) for ed in E1}
                  if R >= 2 else {ed: Fr(1) for ed in E1})
            rat = sum(w1[ed] for ed in tf1) / undir_dists(n, w1)[(n - 1, n)]
            e.check(f't8_p1_n{n}_R{R}', rat == max(Fr(1), (R + 1) / 3))

        # Part 3(a): suffix star incompleteness
        E_star = [(k, n) for k in range(n)]
        e.check(f't8_star_conn_n{n}', is_connected(n, E_star))
        for r in range(n - 1):
            e.check(f't8_star_none_n{n}_r{r}',
                    greedy_prefix_terms(n, r, set(E_star)) is None)

    for n in range(4, CYCLE_N_MAX + 1):
        # Part 2: arbitrary missing period on prefix-quarter graph
        E2 = ([(0, 1), (1, 2), (0, 2), (0, 3), (0, 4), (3, 4)] +
              [(0, j) for j in range(5, n + 1)])
        e.check(f't8_p2_conn_n{n}', is_connected(n, E2))
        tf2 = greedy_prefix_terms(n, 2, set(E2))
        e.check(f't8_p2_terms_n{n}', set(tf2) == {(0, 3), (0, 2)})
        for R in R_vals:
            w2 = ({ed: (R if ed in {(0, 2), (0, 3)} else Fr(1)) for ed in E2}
                  if R >= 2 else {ed: Fr(1) for ed in E2})
            rat = sum(w2[ed] for ed in tf2) / undir_dists(n, w2)[(2, 3)]
            e.check(f't8_p2_n{n}_R{R}', rat == max(Fr(1), R / 2))

        # Part 3(b): general simple span graph joint ratio (n/2) * R
        coarse = [(0, n)] + [(k, k + 1) for k in range(n - 1)]
        fine = [(1, n - 1), (1, n)]
        E3 = coarse + fine
        e.check(f't8_p3_conn_n{n}', is_connected(n, E3))
        tf3 = greedy_prefix_terms(n, n - 1, set(E3))
        e.check(f't8_p3_terms_n{n}', set(tf3) == set(coarse))
        for R in R_vals:
            w3 = {ed: (R if ed in coarse else Fr(1)) for ed in E3}
            rat = sum(w3[ed] for ed in tf3) / undir_dists(n, w3)[(n - 1, n)]
            e.check(f't8_p3_n{n}_R{R}', rat == Fr(n, 2) * R)

    # Emit concrete B = 10^3, R = 10^6 specializations derived from formulas
    R_big = R_vals[-1]
    e.emit('t8_r1e6_final', (R_big + 1) / 3, note='(R+1)/3 at R=10^6')
    e.emit('t8_r1e6_mid', int(R_big / 2), note='R/2 at R=10^6')
    e.emit('t8_r1e6_gen4', int(Fr(4, 2) * R_big), note='(n/2)*R at n=4, R=10^6')


def check_theorems_9_and_10(e: Emitter) -> None:
    """C9–C10 rounding examples, minors of one incidence matrix and sign tests."""
    # Exact floor equivalence over u in [1..40], x in [-100..100]
    floor_checks = 0
    for u in range(1, RHU_U_MAX + 1):
        for x in range(-RHU_X_BOUND, RHU_X_BOUND + 1):
            lhs = (x + (u // 2)) // u
            rhs = (Fr(x, u) + Fr(1, 2)).__floor__()
            if lhs != rhs:
                e.check(f't9_floor_u{u}_x{x}', False)
            floor_checks += 1
    e.check('t9_floor_all', floor_checks == RHU_U_MAX * (2 * RHU_X_BOUND + 1))
    e.emit('t9_floor_count', floor_checks,
           note='exact Euclidean vs rational floor checks')

    # Odd/even Delta_box tightening checks
    delta_cases = [
        ([3, 3], [3], Fr(3, 2)),
        ([1, 1], [2], Fr(1)),
        ([2, 2], [2], Fr(2)),
        ([1000, 1000, 1, 1], [1], Fr(7, 2)),
        ([5, 4, 1], [3, 2], Fr(5, 2)),
    ]
    for idx, (uf, ub, expected) in enumerate(delta_cases):
        box = sum(Fr(u, 2) for u in uf + ub)
        exact = sum(Fr((u - 1) // 2) for u in uf) + sum(Fr(u // 2) for u in ub)
        formula = (sum(1 for u in uf if u >= 2 and u % 2 == 0) +
                   Fr(1, 2) * sum(1 for u in uf + ub if u % 2 == 1))
        e.check(f't9_delta_{idx}', box - exact == formula == expected)

    # Quarterly mixed-scale C_5 exact feasible range [-1000, +998]
    c5_e = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    c5_u = {(0, 1): 1000, (1, 2): 1000, (2, 3): 1, (3, 4): 1, (0, 4): 1}
    feasible_diffs = []
    for d in range(-1005, 1006):
        y = {(0, 1): 0, (1, 2): 0, (2, 3): 0, (3, 4): 0, (0, 4): d}
        arcs = []
        for (i, j) in c5_e:
            u = c5_u[(i, j)]
            arcs.append((i, j, Fr(y[(i, j)] + (u - 1) // 2)))
            arcs.append((j, i, Fr(-y[(i, j)] + u // 2)))
        has_neg, _ = floyd_warshall_exact(5, arcs)
        if not has_neg:
            feasible_diffs.append(d)
    e.check('t9_c5_range', feasible_diffs == list(range(-1000, 999)))
    box_rejected = [d for d in range(-1001, 1002) if d not in feasible_diffs]
    exact_dollar_rejected = [d for d in range(-1000, 1001)
                             if d not in feasible_diffs]
    e.check('t9_box_rejected', box_rejected == [-1001, 999, 1000, 1001])
    e.check('t9_dollar_rejected', exact_dollar_rejected == [999, 1000])
    e.emit('t9_lo', min(feasible_diffs), note='lower bound of mixed-scale C_5 discrepancy')
    e.emit('t9_hi', max(feasible_diffs), note='upper bound of mixed-scale C_5 discrepancy')
    e.emit('t9_a', c5_u[(0, 1)] // 2, note='lower allowance floor(u/2) at u=1000')
    e.emit('t9_b', (c5_u[(0, 1)] - 1) // 2, note='upper allowance floor((u-1)/2) at u=1000')
    box_rad = sum(Fr(u, 2) for u in c5_u.values())
    with localcontext() as ctx:
        ctx.prec = 20
        box_dec = (Decimal(box_rad.numerator) / Decimal(box_rad.denominator)).normalize()
    e.emit('t9_box_rad', box_dec, note='symmetric closed-box radius on mixed-scale C_5')
    e.emit('t9_rej_lo', box_rejected[0], note='negative integer rejected by RHU')
    e.emit('t9_rej_mid', box_rejected[1], note='smallest positive integer rejected by RHU')
    e.emit('t9_rej_hi2', box_rejected[2], note='second positive integer rejected by RHU')
    e.emit('t9_rej_hi3', box_rejected[3], note='largest positive integer rejected by RHU')
    e.emit('t9_box_reject_n', len(box_rejected),
           note='integers rejected relative to naive closed box')

    # C10 total unimodularity check on signGateFiveEdgeGraph
    sg_e = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 4)]
    e.check('t10_sg_conn', is_connected(4, sg_e))
    arc_ends = ([(i, j) for (i, j) in sg_e] + [(j, i) for (i, j) in sg_e] +
                [(r, r - 1) for r in range(1, 5)])
    M_full = [[(1 if dst == v else 0) - (1 if src == v else 0)
               for v in range(5)] for (src, dst) in arc_ends]
    M_red = [row[1:] for row in M_full]
    minor_cnt = 0
    for k in range(1, 5):
        for r_idx in itertools.combinations(range(len(M_red)), k):
            for c_idx in itertools.combinations(range(4), k):
                sub = [[M_red[r][c] for c in c_idx] for r in r_idx]
                det = det_exact(sub)
                if det not in (Fr(-1), Fr(0), Fr(1)):
                    e.check(f't10_tu_{k}_{r_idx}_{c_idx}', False)
                minor_cnt += 1
    e.check('t10_tu_all', minor_cnt > 0)
    e.emit('t10_tu_minors', minor_cnt,
           note='square minors checked for TU on 5-edge sign-gate matrix')

    # False refusal witness
    u_fr = {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 3): 1000, (0, 4): 1000000}
    q_fr = [3400000, 3400000, 3400000, 200000]
    P_fr = [0]
    for q_val in q_fr:
        P_fr.append(P_fr[-1] + q_val)
    y_fr = {ed: round_half_up(u_fr[ed], P_fr[ed[1]] - P_fr[ed[0]])
            for ed in sg_e}
    e.check('t10_fr_y03', y_fr[(0, 3)] == 10200000)
    e.check('t10_fr_y04', y_fr[(0, 4)] == 10000000)
    e.check('t10_fr_diff', y_fr[(0, 4)] - y_fr[(0, 3)] == -200000)
    arcs_fr_signed = ([(i, j, Fr(y_fr[(i, j)] + (u_fr[(i, j)] - 1) // 2))
                       for (i, j) in sg_e] +
                      [(j, i, Fr(-y_fr[(i, j)] + u_fr[(i, j)] // 2))
                       for (i, j) in sg_e])
    arcs_fr = arcs_fr_signed + [(r, r - 1, Fr(0)) for r in range(1, 5)]
    e.check('t10_fr_signed_ok', not bellman_ford_has_neg_cycle(5, arcs_fr_signed))
    e.check('t10_fr_feasible',
            not bellman_ford_has_neg_cycle(5, arcs_fr) and all(x >= 0 for x in q_fr))

    # Cycle false-acceptance witness
    y_cyc = {(0, 1): 1000, (1, 2): 1000, (2, 3): 1000,
             (0, 3): 10000, (0, 4): 15000}
    e.check('t10_cyc_diff', y_cyc[(0, 4)] - y_cyc[(0, 3)] == 5000)
    arcs_cyc_signed = ([(i, j, Fr(y_cyc[(i, j)])) for (i, j) in sg_e] +
                       [(j, i, Fr(-y_cyc[(i, j)])) for (i, j) in sg_e])
    arcs_cyc_nonneg = arcs_cyc_signed + [(r, r - 1, Fr(0)) for r in range(1, 5)]
    e.check('t10_cyc_signed_fail', bellman_ford_has_neg_cycle(5, arcs_cyc_signed))
    e.check('t10_cyc_nonneg_fail', bellman_ford_has_neg_cycle(5, arcs_cyc_nonneg))
    cyc_wt = y_cyc[(0, 1)] + y_cyc[(1, 2)] + y_cyc[(2, 3)] - y_cyc[(0, 3)]
    e.check('t10_cyc_wt', cyc_wt == -7000)

    # Monotonicity false-acceptance witness
    mono_e = [(0, 1), (0, 2), (0, 3), (0, 4)]
    e.check('t10_mono_conn', is_connected(4, mono_e))
    y_mono = {(0, 1): 0, (0, 2): 1500000, (0, 3): 1000000, (0, 4): 2000000}
    mono_hat = y_mono[(0, 4)] - y_mono[(0, 3)]
    e.check('t10_mono_diff', mono_hat == 1000000)
    arcs_ms = ([(i, j, Fr(y_mono[(i, j)])) for (i, j) in mono_e] +
               [(j, i, Fr(-y_mono[(i, j)])) for (i, j) in mono_e])
    arcs_mn = arcs_ms + [(r, r - 1, Fr(0)) for r in range(1, 5)]
    e.check('t10_mono_signed_ok', not bellman_ford_has_neg_cycle(5, arcs_ms))
    e.check('t10_mono_nonneg_fail', bellman_ford_has_neg_cycle(5, arcs_mn))
    mono_wt = y_mono[(0, 3)] + 0 - y_mono[(0, 2)]
    e.check('t10_mono_wt', mono_wt == -500000)

    e.emit('t10_fr_q4', q_fr[3], note='input_param: true Q_4 in false-refusal witness')
    e.emit('t10_fr_q123', q_fr[0], note='input_param: true Q_1..Q_3 in false-refusal')
    e.emit('t10_fr_sum', sum(q_fr), note='true FY sum in false-refusal witness')
    e.emit('t10_fr_y03', y_fr[(0, 3)], note='rounded 9M in false-refusal')
    e.emit('t10_fr_y04', y_fr[(0, 4)], note='rounded FY in false-refusal')
    e.emit('t10_fr_hat', y_fr[(0, 4)] - y_fr[(0, 3)],
           note='naive Q_4 estimate in false-refusal')
    e.emit('t10_cyc_atom', y_cyc[(0, 1)], note='input_param: atomic report in cycle witness')
    e.emit('t10_cyc_y03', y_cyc[(0, 3)], note='input_param: 9M report in cycle witness')
    e.emit('t10_cyc_y04', y_cyc[(0, 4)], note='input_param: FY report in cycle witness')
    e.emit('t10_cyc_hat', y_cyc[(0, 4)] - y_cyc[(0, 3)],
           note='naive Q_4 in cycle false-acceptance')
    e.emit('t10_cyc_wt', cyc_wt, note='negative cycle weight')
    e.emit('t10_mono_y02', y_mono[(0, 2)], note='input_param: reported 6M in monotonicity witness')
    e.emit('t10_mono_y03', y_mono[(0, 3)], note='input_param: reported 9M in monotonicity witness')
    e.emit('t10_mono_y04', y_mono[(0, 4)], note='input_param: reported FY in monotonicity witness')
    e.emit('t10_mono_hat', mono_hat, note='naive Q_4 in monotonicity false-acceptance')
    e.emit('t10_mono_wt', mono_wt, note='negative monotonicity cycle weight')


def check_theorems_11_and_12(e: Emitter) -> None:
    """C11–C12 finite drift and greedy clique partition checks."""
    # (B, K) = (2, 1) equivalence check on [-20, 20]
    for a in range(-20, 21):
        for b in range(-20, 21):
            e.check(f't11_eq21_{a}_{b}',
                    sim_bk(a, b, 2, 1) == ((a + 1) // 2 == (b + 1) // 2))

    # Exhaustive drift max check across ALL admissible even B >= 2, K >= 1
    # with U = B^K <= 64 (41 pairs total). Since each step moves by at most
    # U/2, c <= a + U, so a > U forces c/a < 2 (already beaten by every
    # witness); for a <= U we have b <= 3U/2 and c <= 2U, making [1, 2U]
    # an exact finite reduction over all strictly positive triples.
    pair_count = 0
    for B in range(2, DRIFT_U_EXHAUSTIVE + 1, 2):
        K = 1
        while B**K <= DRIFT_U_EXHAUSTIVE:
            U = B**K
            pair_count += 1
            expected = (Fr(3 * U - 2, U) if B >= 4
                        else (Fr(4) if K >= 2 else Fr(2)))
            # Zero neighborhood
            for x in range(-U, U + 1):
                in_nbhd = (-U // 2 <= x <= U // 2 - 1)
                if sim_bk(0, x, B, K) != in_nbhd:
                    e.check(f't11_zero_B{B}_K{K}_x{x}', False)
            # Exhaustive positive 2-step maximum on complete reduction window [1, 2U]
            best = Fr(1)
            hi = 2 * U
            for b in range(1, hi + 1):
                nbrs = [x for x in range(1, hi + 1) if sim_bk(x, b, B, K)]
                cand = Fr(max(nbrs), min(nbrs))
                if cand > best:
                    best = cand
            e.check(f't11_drift_B{B}_K{K}', best == expected)
            # Witness verification for every pair
            if B >= 4:
                a, b, c = U // 2, U, (3 * U) // 2 - 1
                e.check(f't11_wit_B{B}_K{K}',
                        sim_bk(a, b, B, K) and sim_bk(b, c, B, K)
                        and not sim_bk(a, c, B, K) and Fr(c, a) == expected)
            elif K >= 2:
                e.check(f't11_wit_B{B}_K{K}',
                        sim_bk(1, 2, B, K) and sim_bk(2, 4, B, K)
                        and not sim_bk(1, 4, B, K))
            if U >= 6:
                c0 = U // 2 - 1
                e.check(f't11_zchain_B{B}_K{K}',
                        sim_bk(1, 0, B, K) and sim_bk(0, c0, B, K)
                        and not sim_bk(1, c0, B, K))
            K += 1
    e.emit('t11_drift_pair_count', pair_count,
           note='all admissible even-base pairs (B,K) with B^K <= 64')

    # Concrete decimal witness B = 1000, K = 2 (U = 10^6)
    B_dec, K_dec = 1000, 2
    U_dec = B_dec**K_dec
    a_dec, c_dec = U_dec // 2, (3 * U_dec) // 2 - 1
    e.check('t11_dec_pos',
            sim_bk(a_dec, U_dec, B_dec, K_dec)
            and sim_bk(U_dec, c_dec, B_dec, K_dec)
            and not sim_bk(a_dec, c_dec, B_dec, K_dec))
    e.check('t11_dec_zero',
            sim_bk(1, 0, B_dec, K_dec)
            and sim_bk(0, U_dec // 2 - 1, B_dec, K_dec)
            and not sim_bk(1, U_dec // 2 - 1, B_dec, K_dec))
    dec_drift = Fr(c_dec, a_dec)
    with localcontext() as ctx:
        ctx.prec = 20
        dec_drift_d = (Decimal(dec_drift.numerator) / Decimal(dec_drift.denominator)).normalize()
    e.emit('t11_dec_U', U_dec, note='U = B^K for B=1000, K=2')
    e.emit('t11_dec_zero_lo', -(U_dec // 2), note='zero neighborhood lower end')
    e.emit('t11_dec_zero_hi', U_dec // 2 - 1, note='zero neighborhood upper end')
    e.emit('t11_dec_pos_c', c_dec, note='decimal positive drift witness c')
    e.emit('t11_dec_drift', dec_drift, note='exact 2-step drift ratio at B=1000, K=2')
    e.emit('t11_dec_drift_dec', dec_drift_d, note='exact decimal for positive drift ratio')

    # C12 exhaustive cluster-graph iff on all labeled simple graphs n=0..4
    checked_graphs = 0
    cluster_graphs = 0
    for nv in range(CLUSTER_V_MAX + 1):
        pairs = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
        perms = list(itertools.permutations(range(nv)))
        for mask in range(1 << len(pairs)):
            adj = [[False] * nv for _ in range(nv)]
            for idx, (i, j) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[i][j] = adj[j][i] = True
            parts = {greedy_clique_partition(adj, p) for p in perms}
            indep = len(parts) == 1
            clust = is_cluster_graph(nv, adj)
            if indep != clust:
                e.check(f't12_graph_n{nv}_m{mask}', False)
            checked_graphs += 1
            if clust:
                cluster_graphs += 1
    e.check('t12_exhaustive_all', checked_graphs == 76)
    e.emit('t11_drift_umax', DRIFT_U_EXHAUSTIVE,
           note='input_param: maximum U for exhaustive drift check')
    e.emit('t12_graphs_checked', checked_graphs,
           note='labeled simple graphs checked on 0..4 vertices')
    e.emit('t12_cluster_count', cluster_graphs,
           note='cluster graphs among 0..4-vertex labeled graphs')


def main() -> None:
    e = Emitter()
    check_theorems_1_to_5(e)
    check_theorem_7(e)
    check_theorem_8(e)
    check_theorems_9_and_10(e)
    check_theorems_11_and_12(e)
    e.save()


if __name__ == '__main__':
    main()
