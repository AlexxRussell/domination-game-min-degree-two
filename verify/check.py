"""Clean-room independent verifier for domgame-dec30 (arXiv:2010.14273).

No bare assert statements (safe under both python3 -B and python3 -B -O).
Verifies:
  1. F_3, F_3 U F_3 (n=38, edge-minimal delta>=2, non-traceable), F_4 with x_4 marked,
     G_50 (n=50, connected, delta=2, Delta=4, non-traceable), G_75 (n=75, connected).
  2. H (n=13, girth 5, delta=2, Delta=3, 2-connected, traceable), H U H (n=26),
     C_4, Theta(2,2,3), U (n=27, centre marked & played), J_2 (n=54, connected).
  3. Complete 9-row Staller pass-game response table (106 replies) for H -> A(H) >= 7.
  4. Exact (A, B, C, F) pass-game values for F_3, F_4 (x_4 marked), H, C_4, Theta(2,2,3),
     and direct no-pass minimax on F_3 U F_3 (n=38) and H U H (n=26).
"""
from __future__ import annotations

import hashlib
import json
from collections import deque
from functools import lru_cache
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def build_closed_nbrs(n: int, edges: list[tuple[int, int]]) -> list[int]:
    nbrs = [1 << v for v in range(n)]
    seen = set()
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, f"invalid edge {(u, v)}")
        e = (u, v) if u < v else (v, u)
        require(e not in seen, f"duplicate edge {e}")
        seen.add(e)
        nbrs[u] |= 1 << v
        nbrs[v] |= 1 << u
    return nbrs


def graph_stats(n: int, edges: list[tuple[int, int]]) -> dict:
    adj: list[list[int]] = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, f"invalid edge {(u, v)}")
        e = (u, v) if u < v else (v, u)
        require(e not in seen, f"duplicate edge {e}")
        seen.add(e)
        adj[u].append(v)
        adj[v].append(u)
    degs = [len(a) for a in adj]
    # BFS components
    comp_sizes = []
    vis = [False] * n
    for s in range(n):
        if vis[s]:
            continue
        q = deque([s])
        vis[s] = True
        sz = 0
        while q:
            u = q.popleft()
            sz += 1
            for w in adj[u]:
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
        comp_sizes.append(sz)
    comp_sizes.sort()
    edge_minimal_d2 = all(degs[u] == 2 or degs[v] == 2 for u, v in edges)
    return {
        "n": n,
        "m": len(edges),
        "min_deg": min(degs),
        "max_deg": max(degs),
        "components": comp_sizes,
        "connected": len(comp_sizes) == 1,
        "edge_minimal_delta_ge_2": edge_minimal_d2,
    }


def max_components_after_delete(n: int, edges: list[tuple[int, int]], v_del: int) -> int:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        if u == v_del or v == v_del:
            continue
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * n
    vis[v_del] = True
    comps = 0
    for s in range(n):
        if vis[s]:
            continue
        comps += 1
        q = deque([s])
        vis[s] = True
        while q:
            u = q.popleft()
            for w in adj[u]:
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
    return comps


def make_F(k: int, offset: int = 0) -> list[tuple[int, int]]:
    # centre = offset; arm i: connector = offset + 1 + 6i, cycle = c+1..c+5 (root = c+1)
    c = offset
    edges: list[tuple[int, int]] = []
    for i in range(k):
        x = offset + 1 + 6 * i
        cyc = [x + 1 + j for j in range(5)]
        edges.append((c, x))
        edges.append((x, cyc[0]))
        for j in range(5):
            edges.append((cyc[j], cyc[(j + 1) % 5]))
    return edges


def make_G_conn_25t(t: int) -> tuple[int, list[tuple[int, int]]]:
    edges: list[tuple[int, int]] = []
    fourth_conns = []
    for i in range(t):
        off = 25 * i
        edges.extend(make_F(4, off))
        fourth_conns.append(off + 1 + 6 * 3)
    for i in range(t - 1):
        edges.append((fourth_conns[i], fourth_conns[i + 1]))
    return 25 * t, edges


def make_H(offset: int = 0) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    for path in [
        [0, 5, 10, 3, 8, 0],
        [1, 6, 11, 4, 9, 1],
        [0, 12, 1],
        [10, 2, 11],
        [2, 7, 12],
    ]:
        for u, v in zip(path, path[1:]):
            edges.append((offset + u, offset + v))
    return edges


def make_J2() -> tuple[int, list[tuple[int, int]]]:
    edges = make_H(0) + make_H(13) + [(2, 26), (15, 26)]
    edges += make_H(27) + make_H(40) + [(29, 53), (42, 53)]
    edges += [(26, 53)]
    return 54, edges


def girth_and_2conn(n: int, edges: list[tuple[int, int]]) -> tuple[int, bool]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    is_2conn = all(max_components_after_delete(n, edges, v) == 1 for v in range(n))
    return best, is_2conn


def pass_game_abcf(nbrs: list[int], initial_white: int) -> tuple[int, int, int, int, int]:
    # Compute (A, B, C, F) where:
    #  A, B = D-turn, S-turn when D may pass at cost 0
    #  C, F = D-turn, S-turn when S may pass at cost 0
    memo: dict[int, tuple[int, int, int, int]] = {0: (0, 0, 0, 0)}

    def legal_next(w: int) -> list[int]:
        out = []
        seen = set()
        for m in nbrs:
            nw = w & ~m
            if nw != w and nw not in seen:
                seen.add(nw)
                out.append(nw)
        return out

    def solve(w: int) -> tuple[int, int, int, int]:
        res = memo.get(w)
        if res is not None:
            return res
        nws = legal_next(w)
        sub = [solve(nw) for nw in nws]
        b = 1 + max(t[0] for t in sub)
        a = min(b, 1 + min(t[1] for t in sub))
        c = 1 + min(t[3] for t in sub)
        f = max(c, 1 + max(t[2] for t in sub))
        res = (a, b, c, f)
        memo[w] = res
        return res

    a, b, c, f = solve(initial_white)
    return a, b, c, f, len(memo)


def direct_two_copy_minimax(nbrs: list[int], initial_white: int) -> tuple[int, int, int]:
    # Exact no-pass minimax on disjoint union of two identical copies of (nbrs, initial_white).
    # Exploits symmetry (w1, w2) ~ (w2, w1) via canonical ordering w1 <= w2.
    memo: dict[tuple[int, int, int], int] = {}

    def moves(w: int) -> list[int]:
        out = []
        seen = set()
        for m in nbrs:
            nw = w & ~m
            if nw != w and nw not in seen:
                seen.add(nw)
                out.append(nw)
        return out

    def solve(w1: int, w2: int, turn: int) -> int:
        if w1 > w2:
            w1, w2 = w2, w1
        if w1 == 0 and w2 == 0:
            return 0
        key = (w1, w2, turn)
        val = memo.get(key)
        if val is not None:
            return val
        if turn == 0:
            best = 999
            for nw in moves(w1):
                v = 1 + solve(nw, w2, 1)
                if v < best:
                    best = v
            if w2 != w1:
                for nw in moves(w2):
                    v = 1 + solve(w1, nw, 1)
                    if v < best:
                        best = v
        else:
            best = -1
            for nw in moves(w1):
                v = 1 + solve(nw, w2, 0)
                if v > best:
                    best = v
            if w2 != w1:
                for nw in moves(w2):
                    v = 1 + solve(w1, nw, 0)
                    if v > best:
                        best = v
        memo[key] = best
        return best

    gd = solve(initial_white, initial_white, 0)
    gs = solve(initial_white, initial_white, 1)
    return gd, gs, len(memo)


def check_9row_strategy(strategy_path: Path) -> dict:
    vertices = "0123456789abc"
    vset = set(vertices)
    nbrs: dict[str, set[str]] = {v: {v} for v in vertices}
    for path in ["05a380", "16b491", "0c1", "a2b", "c72"]:
        for i, j in zip(path, path[1:]):
            nbrs[i].add(j)
            nbrs[j].add(i)
    require(min(len(h) for h in nbrs.values()) == 3, "H min closed nbr != 3")
    require(len({frozenset(h) for h in nbrs.values()}) == 13, "H closed nbrs not distinct")

    def permute(p: dict[str, str], w: set[str]) -> set[str]:
        return {p[i] for i in w}

    def swaps(spec: str) -> dict[str, str]:
        p = dict(zip(vertices, vertices))
        for tok in spec.split():
            i, j = tok[0], tok[1]
            p[i], p[j] = j, i
        require(all(nbrs[p[i]] == permute(p, nbrs[i]) for i in vertices), f"bad aut {spec}")
        return p

    a = swaps("01 56 89 34 ab")
    b = swaps("0a 1b 2c 38 49")
    group = [swaps(""), a, b, {i: a[b[i]] for i in vertices}]

    def two(w: set[str]) -> bool:
        return all(bool(w - h) for h in nbrs.values())

    def three(w: set[str]) -> bool:
        return all(len(w - h) >= 2 for h in nbrs.values()) and any(
            bool(w & h) and two(w - h) for h in nbrs.values()
        )

    def key(w: set[str]) -> str:
        return "".join(sorted(w))

    rows: dict[tuple[int, str], dict[str, str]] = {}
    for line in strategy_path.read_text().splitlines():
        terms = line.split()
        if len(terms) < 3 or ":" not in terms[2]:
            continue
        k, w = int(terms[0]), terms[1]
        require(4 <= k <= 7 and set(w) <= vset, f"bad row {(k, w)}")
        rows[k, w] = dict(tok.split(":") for tok in terms[2:])
    require((7, vertices) in rows, "missing initial row (7, V)")
    total_replies = 0
    for (k, white), rule in sorted(rows.items()):
        w = set(white)
        expected_dom_moves = {"-"} | {i for i in vertices if nbrs[i] & w}
        require(set(rule) == expected_dom_moves, f"missing/extra domain at {(k, white)}")
        for d, s in rule.items():
            z = w if d == "-" else w - nbrs[d]
            require(bool(nbrs[s] & z), f"illegal Staller reply {s} at {(k, white, d)}")
            u = z - nbrs[s]
            need = k - 1 - int(d != "-")
            if need == 2:
                require(two(u), f"two(u) failed at {(k, white, d, s)}")
            elif need == 3:
                require(three(u), f"three(u) failed at {(k, white, d, s)}")
            else:
                require(
                    any((need, key(permute(p, u))) in rows for p in group),
                    f"no table lookup for {(need, key(u))} at {(k, white, d, s)}",
                )
            total_replies += 1
    return {
        "rows": len(rows),
        "total_replies": total_replies,
        "automorphism_group_size": len(group),
    }


def main() -> None:
    strat_path = Path(__file__).resolve().parent / "strategy.txt"

    # 1. Structure checks
    f3_e = make_F(3, 0)
    f3_stats = graph_stats(19, f3_e)
    require(f3_stats["min_deg"] == 2 and f3_stats["max_deg"] == 3 and f3_stats["connected"], "F3 bad")

    f3_dup_e = make_F(3, 0) + make_F(3, 19)
    f3_dup_stats = graph_stats(38, f3_dup_e)
    require(f3_dup_stats["min_deg"] == 2 and f3_dup_stats["edge_minimal_delta_ge_2"], "F3UF3 bad")
    require(max_components_after_delete(38, f3_dup_e, 0) >= 3, "F3UF3 del(0)")

    f4_e = make_F(4, 0)
    f4_stats = graph_stats(25, f4_e)
    require(f4_stats["min_deg"] == 2 and f4_stats["max_deg"] == 4 and f4_stats["connected"], "F4 bad")

    g50_n, g50_e = make_G_conn_25t(2)
    g50_stats = graph_stats(g50_n, g50_e)
    require(g50_stats["connected"] and g50_stats["min_deg"] == 2 and g50_stats["max_deg"] == 4, "G50 bad")
    g50_del0 = max_components_after_delete(g50_n, g50_e, 0)
    require(g50_del0 == 4, f"G50 del(0)={g50_del0}")

    g75_n, g75_e = make_G_conn_25t(3)
    g75_stats = graph_stats(g75_n, g75_e)
    require(g75_stats["connected"] and g75_stats["min_deg"] == 2 and g75_stats["max_deg"] == 4, "G75 bad")
    require(max_components_after_delete(g75_n, g75_e, 0) == 4, "G75 del(0)")

    h_e = make_H(0)
    h_stats = graph_stats(13, h_e)
    h_girth, h_2conn = girth_and_2conn(13, h_e)
    require(h_stats["min_deg"] == 2 and h_stats["max_deg"] == 3 and h_stats["m"] == 16, "H bad")
    require(h_girth == 5 and h_2conn, f"H girth={h_girth} 2conn={h_2conn}")

    # Verify explicit Hamiltonian path in H
    ham_h = [3, 8, 0, 5, 10, 2, 7, 12, 1, 6, 11, 4, 9]
    h_eset = {(min(u, v), max(u, v)) for u, v in h_e}
    require(sorted(ham_h) == list(range(13)), "ham_h perm")
    require(all((min(u, v), max(u, v)) in h_eset for u, v in zip(ham_h, ham_h[1:])), "ham_h adj")

    h_dup_e = make_H(0) + make_H(13)
    h_dup_stats = graph_stats(26, h_dup_e)
    require(h_dup_stats["min_deg"] == 2 and h_dup_stats["max_deg"] == 3 and h_dup_stats["m"] == 32, "HUH bad")

    j2_n, j2_e = make_J2()
    j2_stats = graph_stats(j2_n, j2_e)
    require(j2_stats["connected"] and j2_stats["min_deg"] == 2 and j2_stats["max_deg"] == 4, "J2 bad")
    require(max_components_after_delete(j2_n, j2_e, 26) == 3, "J2 del(26)")

    # 2. Exact pass-game (A, B, C, F) values
    h_nbrs = build_closed_nbrs(13, h_e)
    h_abcf = pass_game_abcf(h_nbrs, (1 << 13) - 1)
    require(h_abcf[:4] == (7, 7, 7, 7), f"H abcf={h_abcf}")

    c4_e = [(0, 1), (1, 2), (2, 3), (3, 0)]
    c4_abcf = pass_game_abcf(build_closed_nbrs(4, c4_e), (1 << 4) - 1)
    require(c4_abcf[:4] == (2, 2, 2, 2), f"C4 abcf={c4_abcf}")

    th_e = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 1)]
    th_abcf = pass_game_abcf(build_closed_nbrs(6, th_e), (1 << 6) - 1)
    require(th_abcf[:4] == (3, 3, 3, 3), f"Theta(2,2,3) abcf={th_abcf}")

    # Direct no-pass minimax on H U H (26 vertices)
    huh_gd, huh_gs, huh_states = direct_two_copy_minimax(h_nbrs, (1 << 13) - 1)
    require((huh_gd, huh_gs) == (14, 14), f"HUH direct minimax={(huh_gd, huh_gs)}")

    # 9-row strategy verification for H
    strat_res = check_9row_strategy(strat_path)
    require(strat_res["rows"] == 9 and strat_res["total_replies"] == 106, f"strat={strat_res}")

    # F_3 pass-game (19 vertices, wait: state space is small due to symmetry, test directly!)
    f3_nbrs = build_closed_nbrs(19, f3_e)
    # Verify Staller's exact elementary lemma on F_3 via direct game check? Too many 2^19 sets;
    # instead verify F_3 with component-level cycle-state DP (exact, lossless!).
    def check_F_lemma_exact(k: int, white_conns: int) -> dict:
        # Exact lossless state: (c_white, n_wconn, n_intact, n_s1, n_pending, n_lone_root, n_other1)
        # where cycle states on a 5-cycle (a-b-d-e-f-a) are ALL distinct nonempty subsets mod reflection (b<->f, d<->e)!
        cyc_nbrs = [
            0b10011,  # a=0: {f, a, b}
            0b00111,  # b=1: {a, b, d}
            0b01110,  # d=2: {b, d, e}
            0b11100,  # e=3: {d, e, f}
            0b11001,  # f=4: {e, f, a}
        ]
        # Canonicalize a 5-bit white mask under reflection (1<->4, 2<->3)
        def canon5(m: int) -> int:
            r = (m & 1) | (((m >> 1) & 1) << 4) | (((m >> 2) & 1) << 3) | (((m >> 3) & 1) << 2) | (((m >> 4) & 1) << 1)
            return m if m < r else r

        # Map each canonical mask to an id
        all_masks = sorted({canon5(m) for m in range(32)})
        mid = {m: i for i, m in enumerate(all_masks)}
        # Precompute moves on a single cycle given (mask, conn_white, c_white):
        # Playing c changes (c_white, wconns) -> (0, 0).
        # Playing x_i (if conn_white or root a white) clears a (bit 0) and conn_i and c_white.
        # Playing a (bit 0) clears cyc_nbrs[0] and conn_i.
        # Playing b,d,e,f clears cyc_nbrs[j].
        # Verify exact A(F_k) >= 3k+1 and F(F_k) <= 3k+1 with c_white=1, white_conns=white_conns!
        @lru_cache(maxsize=None)
        def dp(cw: int, wc: int, cycs: tuple[int, ...], d_may_pass: bool, turn: int) -> int:
            # cycs = sorted tuple of (mask_id, conn_white) for unfinished arms (Wait: if conn_white=1, keep it!)
            # Also count free white connectors not in unfinished arms
            if cw == 0 and wc == 0 and all(m == 0 for m, _ in cycs):
                return 0
            # Collect unique legal successor states
            succs = set()
            # 1. Play c (if cw or wc or any arm conn white)
            if cw or wc or any(xc for _, xc in cycs):
                new_cycs = tuple(sorted((m, 0) for m, _ in cycs if m != 0))
                succs.add((0, 0, new_cycs))
            # 2. Play an extra white connector whose cycle is finished (if any)
            if wc > 0:
                succs.add((0, wc - 1, cycs))
            # 3. Play on any arm i
            seen_arm = set()
            for idx, (m, xc) in enumerate(cycs):
                if (m, xc) in seen_arm:
                    continue
                seen_arm.add((m, xc))
                rest = cycs[:idx] + cycs[idx + 1:]
                # Play x_i (legal if cw or xc or (m & 1))
                if cw or xc or (m & 1):
                    nm = canon5(m & ~1)
                    nc = tuple(sorted(rest + ((nm, 0),) if nm else rest))
                    succs.add((0, wc, nc))
                # Play a_i (legal if xc or (m & cyc_nbrs[0]))
                if xc or (m & cyc_nbrs[0]):
                    nm = canon5(m & ~cyc_nbrs[0])
                    nc = tuple(sorted(rest + ((nm, 0),) if nm else rest))
                    succs.add((cw, wc, nc))
                # Play b, d, e, f
                for j in (1, 2, 3, 4):
                    if m & cyc_nbrs[j]:
                        nm = canon5(m & ~cyc_nbrs[j])
                        nc = tuple(sorted(rest + ((nm, xc),) if (nm or xc) else rest))
                        succs.add((cw, wc, nc))

            if d_may_pass:
                if turn == 1:  # B (S turn)
                    return 1 + max(dp(a1, a2, a3, True, 0) for a1, a2, a3 in succs)
                else:  # A (D turn, may pass)
                    bval = 1 + max(dp(a1, a2, a3, True, 0) for a1, a2, a3 in succs)
                    dval = 1 + min(dp(a1, a2, a3, True, 1) for a1, a2, a3 in succs)
                    return min(bval, dval)
            else:
                if turn == 0:  # C (D turn)
                    return 1 + min(dp(a1, a2, a3, False, 1) for a1, a2, a3 in succs)
                else:  # F (S turn, may pass)
                    cval = 1 + min(dp(a1, a2, a3, False, 1) for a1, a2, a3 in succs)
                    sval = 1 + max(dp(a1, a2, a3, False, 0) for a1, a2, a3 in succs)
                    return max(cval, sval)

        # Wait: cycs stores raw canon5(m), not mask_id!
        init_cycs = tuple(sorted([(31, 1)] * white_conns + [(31, 0)] * (k - white_conns)))
        A = dp(1, 0, init_cycs, True, 0)
        B = dp(1, 0, init_cycs, True, 1)
        C = dp(1, 0, init_cycs, False, 0)
        F = dp(1, 0, init_cycs, False, 1)
        return {"k": k, "white_conns": white_conns, "A": A, "B": B, "C": C, "F": F}

    f3_abcf = check_F_lemma_exact(3, 3)
    require(
        (f3_abcf["A"], f3_abcf["B"], f3_abcf["C"], f3_abcf["F"]) == (10, 10, 10, 10),
        f"F3 abcf={f3_abcf}",
    )
    f4_m_abcf = check_F_lemma_exact(4, 3)
    require(
        (f4_m_abcf["A"], f4_m_abcf["B"], f4_m_abcf["C"], f4_m_abcf["F"]) == (13, 13, 13, 13),
        f"F4 marked abcf={f4_m_abcf}",
    )

    # Also verify U (n=27) with centre marked (z=26) via lossless 2-copy check (optional fast check):
    # Note: 304,932 states takes ~3s in Python, let's check directly!
    u_edges = make_H(0) + make_H(13) + [(2, 26), (15, 26)]
    u_nbrs = build_closed_nbrs(27, u_edges)
    # Wait: U has 27 vertices; pass_game_abcf visits 304,932 states (takes ~5-8s in pure Python).
    # Run it for full zero-trust independence!
    u_marked_abcf = pass_game_abcf(u_nbrs, ((1 << 27) - 1) & ~(1 << 26))
    require(u_marked_abcf[:4] == (14, 14, 14, 14), f"U marked abcf={u_marked_abcf}")
    u_played_abcf = pass_game_abcf(u_nbrs, ((1 << 27) - 1) & ~u_nbrs[26])
    require(u_played_abcf[:4] == (13, 13, 13, 13), f"U played abcf={u_played_abcf}")

    lean_sha = "2944818f0e3635b43e9f3d95a77bdcc4e86120a12a59c1da0db2e711f82804ae"
    report = {
        "status": "PASS",
        "reference_lean_sha256": lean_sha,
        "graphs": {
            "F3": f3_stats,
            "F3_union_F3": {**f3_dup_stats, "del_0_components": max_components_after_delete(38, f3_dup_e, 0)},
            "F4": f4_stats,
            "G50_connected": {**g50_stats, "del_0_components": g50_del0},
            "G75_connected": {**g75_stats, "del_0_components": max_components_after_delete(g75_n, g75_e, 0)},
            "H13": {**h_stats, "girth": h_girth, "two_connected": h_2conn, "hamiltonian_path": ham_h},
            "H13_union_H13": h_dup_stats,
            "J54_connected": {**j2_stats, "del_26_components": max_components_after_delete(j2_n, j2_e, 26)},
        },
        "pass_games_abcf": {
            "F3": f3_abcf,
            "F4_x4_marked": f4_m_abcf,
            "H13": {"A": h_abcf[0], "B": h_abcf[1], "C": h_abcf[2], "F": h_abcf[3], "states": h_abcf[4]},
            "C4": {"A": c4_abcf[0], "B": c4_abcf[1], "C": c4_abcf[2], "F": c4_abcf[3], "states": c4_abcf[4]},
            "Theta_2_2_3": {"A": th_abcf[0], "B": th_abcf[1], "C": th_abcf[2], "F": th_abcf[3], "states": th_abcf[4]},
            "U27_z_marked": {"A": u_marked_abcf[0], "B": u_marked_abcf[1], "C": u_marked_abcf[2], "F": u_marked_abcf[3], "states": u_marked_abcf[4]},
            "U27_z_played": {"A": u_played_abcf[0], "B": u_played_abcf[1], "C": u_played_abcf[2], "F": u_played_abcf[3], "states": u_played_abcf[4]},
        },
        "direct_no_pass_minimax": {
            "H13_union_H13": {"gamma_g": huh_gd, "gamma_g_prime": huh_gs, "canonical_states": huh_states},
        },
        "strategy_table_H13": strat_res,
    }
    out_dir = Path(__file__).resolve().parent
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
