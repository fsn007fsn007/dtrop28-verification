#!/usr/bin/env python3
"""
Standalone, self-contained clean-room verifier for the d_trop(7) = 28 package.
Requires ONLY files shipped inside this archive (reads only bundled archive files; zero hardcoded paths).

Verifies:
  1. Unconditional arm periodicity (81-state DP: v_5 = v_2 + 8, 2,160 arm curves).
  2. First-principles EEXC[12][30][30] reconstruction (0/10,800 mismatches for both L=1 and L=4).
  3. Bit-for-bit consistency between bfs_data_central.h and DTrop28/Data28.lean, plus exact
     SHA-256 digests with explicit JSON serialization specification.
  4. Paired empty-profile evaluation min_i(INIT_i + FIN_i) = 0 (all paired sums in [0, 7]).
  5. Independent generic rooted-tree DP (directly from f(v) + sum_{u~v} h(f(u)) >= 7) vs. A_28:
     - Brute force (|V| <= 5)
     - Exhaustive single-arm (n <= 3, L <= 10)
     - Multi-arm (n <= 2)
     - Long arms (L up to 200) & joint (p, q) extremes
     - All 784/784 CERT28 entries (vertex count range [3, 105], margins [1, 7], exact histogram).
"""
import argparse
import hashlib
import itertools
import json
import re
import time
from pathlib import Path

INF = 10**9


def h_help(x: int) -> int:
    return max(x - 1, 0)


def base_L(L: int) -> int:
    return 8 * (L // 3) if (L % 3 in (0, 1)) else 8 * (L // 3 + 1) - 1


def arm_excess(L: int, a: int, d: int) -> int:
    if L == 1:
        if d == 0 and a == 7:
            return 0
        if d == 0 and a == 6:
            return 1
        if d >= 1 and a + d >= 6:
            return d + 1
        return INF
    r = L % 3
    if r == 2:
        return 0 if (d == 0 and a >= 1) else 1
    if r == 0:
        return d + (1 if (d >= 1 and a + d <= 5) else 0)
    # r == 1, L >= 4
    m = max(7 - a, d + 1 if d >= 1 else 0)
    bump = 1 if (a >= 1 and a + d <= 5 and (a, d) != (1, 0)) else 0
    return m + bump


def verify_part1_arm_periodicity() -> dict:
    # 81-state path DP v_L(pp, p)
    v = {}
    v1 = {}
    for pp in range(9):
        for p in range(9):
            v1[(pp, p)] = p if (p + h_help(pp) >= 7) else INF
    v[1] = v1
    for L in range(2, 31):
        prev = v[L - 1]
        cur = {}
        for pp in range(9):
            for p in range(9):
                best = INF
                for nxt in range(9):
                    if p + h_help(pp) + h_help(nxt) >= 7:
                        val = prev[(p, nxt)]
                        if val < INF and p + val < best:
                            best = p + val
                cur[(pp, p)] = best
        v[L] = cur

    v5_ok = all(
        (v[5][k] == INF and v[2][k] == INF) or (v[5][k] == v[2][k] + 8)
        for k in v[2]
    )
    l1_vs_l4 = sum(
        1 for k in v[1]
        if not ((v[4][k] == INF and v[1][k] == INF) or (v[4][k] == v[1][k] + 8))
    )

    curve_checks = 0
    curve_mismatches = 0
    x0_vs_x1_diffs = 0
    for L in range(1, 31):
        # Compute c_L(x, d) via DP for L <= 10 or periodicity for L > 10
        vL = v[L]  # direct path DP for all L <= 30
        for d in range(8):
            vals = {}
            for x in range(9):
                best = INF
                for y in range(9):
                    if h_help(y) == d:
                        if vL[(x, y)] < best:
                            best = vL[(x, y)]
                vals[x] = best
                pred = INF if arm_excess(L, h_help(x), d) >= INF else base_L(L) + arm_excess(L, h_help(x), d)
                curve_checks += 1
                if best != pred:
                    curve_mismatches += 1
            if vals[0] != vals[1]:
                x0_vs_x1_diffs += 1

    assert v5_ok and curve_mismatches == 0 and x0_vs_x1_diffs == 0
    return {
        "v5_eq_v2_plus_8_all_81": v5_ok,
        "l1_vs_l4_state_diffs": l1_vs_l4,
        "curve_checks": curve_checks,
        "curve_mismatches": curve_mismatches,
        "x0_vs_x1_diffs": x0_vs_x1_diffs,
    }


def parse_c_header(header_path: Path) -> dict:
    txt = header_path.read_text(encoding="utf-8")

    def parse_arr(name: str) -> list[int]:
        m = re.search(rf"\b{name}\b[^=]*=\s*(\{{.*?\}});", txt, re.S)
        assert m, f"Array {name} not found in {header_path}"
        return [int(x) for x in re.findall(r"-?\d+", m.group(1))]

    init28 = parse_arr("INIT28")
    fin28 = parse_arr("FIN28")
    base12 = parse_arr("BASE12")
    mc12 = parse_arr("MC12")
    n2c12 = parse_arr("N2C12")
    bof30 = parse_arr("BOF30")
    aof30 = parse_arr("AOF30")
    nmat_flat = parse_arr("NMAT28")
    eexc_flat = parse_arr("EEXC12")

    assert len(init28) == 28 and len(fin28) == 28
    assert len(base12) == 12 and len(mc12) == 12 and len(n2c12) == 12
    assert len(bof30) == 30 and len(aof30) == 30
    assert len(nmat_flat) == 12 * 28 * 28
    assert len(eexc_flat) == 12 * 30 * 30

    nmat = [
        [nmat_flat[c * 784 + i * 28 : c * 784 + (i + 1) * 28] for i in range(28)]
        for c in range(12)
    ]
    eexc = [
        [eexc_flat[c * 900 + s * 30 : c * 900 + (s + 1) * 30] for s in range(30)]
        for c in range(12)
    ]
    return {
        "INIT": init28,
        "FIN": fin28,
        "BASE": base12,
        "MC": mc12,
        "N2C": n2c12,
        "BOF": bof30,
        "AOF": aof30,
        "NMAT": nmat,
        "EEXC": eexc,
    }


def parse_lean_data(lean_path: Path) -> dict:
    txt = lean_path.read_text(encoding="utf-8")

    def extract_def(name: str) -> str:
        m = re.search(rf"def {name}\b[^\n]*:=([^\n]*(?:\n(?!def |theorem |private |end )[^\n]*)*)", txt)
        assert m, f"def {name} not found in {lean_path}"
        return m.group(1)

    def parse_int_list(block: str) -> list[int]:
        return [int(x) for x in re.findall(r"-?\d+", block)]

    init28 = parse_int_list(extract_def("INIT28"))
    fin28 = parse_int_list(extract_def("FIN28"))
    base12 = parse_int_list(extract_def("BASE12"))
    mc12 = parse_int_list(extract_def("MC12"))
    n2c12 = parse_int_list(extract_def("N2C12"))
    nmat_flat = parse_int_list(extract_def("NMAT28"))
    nmat = [
        [nmat_flat[c * 784 + i * 28 : c * 784 + (i + 1) * 28] for i in range(28)]
        for c in range(12)
    ]

    def parse_profiles(block: str) -> list[list[list[int]]]:
        # Strip Lean # prefix on arrays
        s = block.replace("#[", "[")
        s = re.sub(r"--.*", "", s)
        return json.loads(s)

    cert_p = parse_profiles(extract_def("CERT28_P"))
    cert_q = parse_profiles(extract_def("CERT28_Q"))
    cert_m_flat = parse_int_list(extract_def("CERT28_M"))
    cert_m = [cert_m_flat[i * 28 : (i + 1) * 28] for i in range(28)]
    return {
        "INIT": init28,
        "FIN": fin28,
        "BASE": base12,
        "MC": mc12,
        "N2C": n2c12,
        "NMAT": nmat,
        "CERT_P": cert_p,
        "CERT_Q": cert_q,
        "CERT_M": cert_m,
    }


def verify_eexc_from_first_principles(cdata: dict) -> dict:
    """Reconstruct all 12x30x30 = 10,800 EEXC entries from first principles."""
    bof, aof, mc, n2c, eexc = cdata["BOF"], cdata["AOF"], cdata["MC"], cdata["N2C"], cdata["EEXC"]
    state_idx = {(aof[s], bof[s]): s for s in range(30)}
    assert len(state_idx) == 30

    def cap_b(bp: int) -> int:
        return 7 if bp == 0 else max(0, 6 - bp)

    results = {}
    for kind1_L in (1, 4):
        mismatches = 0
        for ci in range(12):
            m_cnt = mc[ci]
            n2_cnt = n2c[ci]
            for s in range(30):
                a, b = aof[s], bof[s]
                xs = [0, 1] if b == 0 else [b + 1]
                for t in range(30):
                    ap, bp = aof[t], bof[t]
                    if ap != min(b, cap_b(bp)):
                        expected = 999
                    else:
                        best = INF
                        for x in xs:
                            need = max(0, 7 - x - a - bp)
                            # DP over m_cnt arms of length kind1_L + n2_cnt arms of length 2
                            dp = [INF] * 8
                            dp[0] = 0
                            for arm_L in [kind1_L] * m_cnt + [2] * n2_cnt:
                                ndp = [INF] * 8
                                for cur_h in range(8):
                                    if dp[cur_h] >= INF:
                                        continue
                                    for d in range(8):
                                        ex = arm_excess(arm_L, h_help(x), d)
                                        if ex < INF:
                                            nh = min(7, cur_h + d)
                                            val = dp[cur_h] + ex
                                            if val < ndp[nh]:
                                                ndp[nh] = val
                                dp = ndp
                            arm_ex = min(dp[need:])
                            if arm_ex < INF and x + arm_ex < best:
                                best = x + arm_ex
                        expected = 999 if best >= INF else best
                    if eexc[ci][s][t] != expected:
                        mismatches += 1
        assert mismatches == 0, f"EEXC mismatch for kind1_L={kind1_L}: {mismatches}"
        results[f"eexc_mismatches_L{kind1_L}"] = mismatches
    results["eexc_total_entries"] = 10800
    return results


def generic_tree_dp_gamma(profile: list[list[int]]) -> int:
    """
    Independent exact rooted-tree DP directly from the [7]-Roman domination definition:
    f(v) in {0..8}, f(v) + sum_{u~v} h(f(u)) >= 7, minimize sum f(v).
    No arm-curve formulas or column reductions are used.
    """
    # Build adjacency list of spine-and-arm tree
    n = len(profile)
    assert n >= 1
    adj: list[list[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    for i, col in enumerate(profile):
        for L in col:
            assert L >= 1
            prev = i
            for _ in range(L):
                u = len(adj)
                adj.append([prev])
                adj[prev].append(u)
                prev = u

    # Root at 0, iterative post-order
    V = len(adj)
    parent = [-1] * V
    order = [0]
    for u in order:
        for w in adj[u]:
            if w != parent[u]:
                parent[w] = u
                order.append(w)

    # dp[u][x][ph] = min cost in subtree(u) when f(u)=x and parent provides help ph in 0..7
    # Wait: even simpler, dp[u][x][need_rem] or dp_up[u][x][px_help]
    # For a node u with children c_1..c_k, given f(u)=x and parent help ph:
    # we need x + ph + sum h(f(c_j)) >= 7, and each child c_j gets parent help h(x).
    dp_child_best = [[INF] * 9 for _ in range(V)]  # dp_child_best[u][ph] not needed; store dp[u][x] given parent_help=ph
    # Store dp[u][ph][x] = min sum in subtree(u) given parent help ph and f(u)=x
    dp = [[[INF] * 9 for _ in range(8)] for _ in range(V)]

    for u in reversed(order):
        children = [w for w in adj[u] if w != parent[u]]
        for x in range(9):
            hx = h_help(x)
            # Combine children: knapsack on total help from children capped at 7
            ks = [INF] * 8
            ks[0] = 0
            for c in children:
                # Best cost of child c for each help level hc = h(f(c)) in 0..7
                c_by_h = [INF] * 8
                for xc in range(9):
                    hc = h_help(xc)
                    val = dp[c][hx][xc]
                    if val < c_by_h[hc]:
                        c_by_h[hc] = val
                nks = [INF] * 8
                for cur_h in range(8):
                    if ks[cur_h] >= INF:
                        continue
                    for hc in range(8):
                        if c_by_h[hc] < INF:
                            nh = min(7, cur_h + hc)
                            val = ks[cur_h] + c_by_h[hc]
                            if val < nks[nh]:
                                nks[nh] = val
                ks = nks
            for ph in range(8):
                need = max(0, 7 - x - ph)
                best = min(ks[need:])
                dp[u][ph][x] = INF if best >= INF else x + best

    return min(dp[0][0])


def brute_force_gamma(profile: list[list[int]]) -> int:
    n = len(profile)
    adj: list[list[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    for i, col in enumerate(profile):
        for L in col:
            prev = i
            for _ in range(L):
                u = len(adj)
                adj.append([prev])
                adj[prev].append(u)
                prev = u
    V = len(adj)
    assert V <= 5
    best = INF
    for f in itertools.product(range(9), repeat=V):
        s = sum(f)
        if s >= best:
            continue
        ok = True
        for v in range(V):
            if f[v] + sum(h_help(f[u]) for u in adj[v]) < 7:
                ok = False
                break
        if ok:
            best = s
    return best


def eval_automaton28(cdata: dict, profile: list[list[int]]) -> int:
    init28, fin28, base12, nmat = cdata["INIT"], cdata["FIN"], cdata["BASE"], cdata["NMAT"]
    v = list(init28)
    for col in profile:
        m = sum(1 for L in col if L % 3 == 1)
        n2 = sum(1 for L in col if L % 3 == 2)
        ci = 4 * min(m, 2) + min(n2, 3)
        bc = sum(base_L(L) for L in col)
        shift = bc - base12[ci]
        M = nmat[ci]
        nv = [INF] * 28
        for j in range(28):
            best = INF
            for i in range(28):
                val = v[i] + M[i][j] + shift
                if val < best:
                    best = val
            nv[j] = best
        v = nv
    return min(v[i] + fin28[i] for i in range(28))


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone clean-room verifier for d_trop(7)=28.")
    parser.add_argument("--json-out", type=str, default=None, help="Optional JSON summary output path.")
    args = parser.parse_args()

    t0 = time.time()
    verif_dir = Path(__file__).resolve().parent
    pkg_root = verif_dir.parent
    c_header = verif_dir / "bfs_data_central.h"
    lean_data_path = pkg_root / "dtrop28_lean" / "DTrop28" / "Data28.lean"

    part1 = verify_part1_arm_periodicity()
    cdata = parse_c_header(c_header)
    ldata = parse_lean_data(lean_data_path)

    # Bit-for-bit Lean == C check
    for key in ("INIT", "FIN", "BASE", "MC", "N2C", "NMAT"):
        assert cdata[key] == ldata[key], f"Mismatch between C header and Data28.lean on {key}"

    # Explicit JSON serialization digests
    canonical_json = json.dumps([cdata["INIT"], cdata["FIN"], cdata["NMAT"]])  # Python default separators (', ', ': ')
    canonical_sha256 = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    full_tables_sha256 = hashlib.sha256(
        json.dumps(
            [cdata["INIT"], cdata["FIN"], cdata["BASE"], cdata["MC"], cdata["N2C"],
             cdata["BOF"], cdata["AOF"], cdata["NMAT"], cdata["EEXC"],
             ldata["CERT_P"], ldata["CERT_Q"], ldata["CERT_M"]],
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()

    # Realizable-need (p, q)-shift exchange lemma verification:
    # For all b in 0..7, realizable need <= cap(b), n2c in 0..3, p in 0..5, q in 0..5:
    #   Phi(m=2+p, n2=n2c, b, need) == Phi(m=2, n2=n2c, b, need) + p*(7-b)
    #   Phi(m=mc, n2=3+q, b, need)  == Phi(m=mc, n2=3, b, need)  + (q if b==0 else 0)
    def phi_multiset(m_cnt: int, n2_cnt: int, b: int, need: int, kind1_L: int = 4) -> int:
        dp = [INF] * 8
        dp[0] = 0
        for arm_L in [kind1_L] * m_cnt + [2] * n2_cnt:
            ndp = [INF] * 8
            for cur_h in range(8):
                if dp[cur_h] >= INF:
                    continue
                for d in range(8):
                    ex = arm_excess(arm_L, b, d)
                    if ex < INF:
                        nh = min(7, cur_h + d)
                        val = dp[cur_h] + ex
                        if val < ndp[nh]:
                            ndp[nh] = val
            dp = ndp
        return min(dp[need:])

    exchange_checks = 0
    for b in range(8):
        cap_b = 7 if b == 0 else max(0, 6 - b)
        for need in range(cap_b + 1):
            for n2c in range(4):
                base_p = phi_multiset(2, n2c, b, need, 4)
                for p in range(1, 6):
                    for k1L in (1, 4):
                        val = phi_multiset(2 + p, n2c, b, need, k1L)
                        assert val == base_p + p * (7 - b), f"p-shift fail b={b} need={need} n2c={n2c} p={p}"
                        exchange_checks += 1
            for mc in range(3):
                base_q = phi_multiset(mc, 3, b, need, 4)
                for q in range(1, 6):
                    val = phi_multiset(mc, 3 + q, b, need, 4)
                    assert val == base_q + (q if b == 0 else 0), f"q-shift fail b={b} need={need} mc={mc} q={q}"
                    exchange_checks += 1

    # Empty-word paired evaluation
    paired_empty = [cdata["INIT"][i] + cdata["FIN"][i] for i in range(28)]
    empty_eval = min(paired_empty)
    assert empty_eval == 0, f"Expected paired min_i(INIT_i + FIN_i) == 0, got {empty_eval}"

    # First-principles EEXC reconstruction
    eexc_res = verify_eexc_from_first_principles(cdata)

    # Brute force (|V| <= 5)
    bf_profiles = [
        [[]], [[1]], [[2]], [[3]], [[4]], [[1, 1]], [[1, 2]], [[1, 1, 1]], [[2, 2]], [[1, 1, 1, 1]],
        [[], []], [[1], []], [[], [1]], [[2], []], [[1], [1]], [[3], []], [[1, 1], []], [[2], [1]],
        [[], [], []], [[1], [], []], [[], [1], []],
    ]
    for p in bf_profiles:
        g_bf = brute_force_gamma(p)
        g_dp = generic_tree_dp_gamma(p)
        g_aut = eval_automaton28(cdata, p)
        assert g_bf == g_dp == g_aut, f"Brute mismatch on {p}: {g_bf}, {g_dp}, {g_aut}"

    # Exhaustive single-arm n <= 3, C in {[], [1]..[10]}
    cols_1 = [[]] + [[L] for L in range(1, 11)]
    single_checks = 0
    for n in (1, 2, 3):
        for p in itertools.product(cols_1, repeat=n):
            pl = list(p)
            assert generic_tree_dp_gamma(pl) == eval_automaton28(cdata, pl)
            single_checks += 1

    # Multi-arm & long-arm & joint (p, q) spot checks
    multi_cols = [
        [], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10],
        [1, 1], [1, 2], [2, 2], [1, 1, 1], [2, 2, 2], [1, 1, 2, 2], [1, 1, 1, 2, 2, 2, 2],
        [3, 6], [4, 7, 10], [2, 5, 8, 11], [1, 2, 3, 4, 5],
    ]
    multi_checks = 0
    for n in (1, 2):
        for p in itertools.product(multi_cols, repeat=n):
            pl = list(p)
            assert generic_tree_dp_gamma(pl) == eval_automaton28(cdata, pl)
            multi_checks += 1

    extreme_profiles = (
        [[[L]] for L in (11, 25, 50, 100, 199, 200)]
        + [[[1] * k] for k in (25, 26, 30, 40)]
        + [[[2] * k] for k in (25, 26, 30, 40)]
        + [[[1] * 28 + [2] * 29], [[4] * 28 + [5] * 29], [[], [1] * 27 + [2] * 27, [2]]]
    )
    for pl in extreme_profiles:
        assert generic_tree_dp_gamma(pl) == eval_automaton28(cdata, pl)

    # CERT28: all 784 entries via independent generic tree DP + A_28 + margins
    cert_p, cert_q, cert_m = ldata["CERT_P"], ldata["CERT_Q"], ldata["CERT_M"]
    v_counts = []
    max_v_positions = []
    for i in range(28):
        for j in range(28):
            prof = cert_p[i] + cert_q[j]
            v_cnt = len(prof) + sum(sum(c) for c in prof)
            v_counts.append(v_cnt)
            if v_cnt == 105:
                max_v_positions.append((i, j))
            g_dp = generic_tree_dp_gamma(prof)
            g_aut = eval_automaton28(cdata, prof)
            assert g_dp == g_aut == cert_m[i][j], f"CERT28 mismatch at ({i},{j})"

    hist: dict[int, int] = {}
    for i in range(28):
        for j in range(i + 1, 28):
            margin = cert_m[i][j] + cert_m[j][i] - cert_m[i][i] - cert_m[j][j]
            assert margin >= 1, f"Non-positive margin at ({i},{j}): {margin}"
            hist[margin] = hist.get(margin, 0) + 1

    # Lemma 4.2(1): 8,960 mixed L=1 / L=4 arm witness-exchange checks
    def _arm_dp_table(L: int) -> list[list[int]]:
        INF = 10**9
        v = [[INF] * 8 for _ in range(8)]
        for b in range(8):
            for x in range(9):
                if b + x >= 7:
                    d = max(x - 1, 0)
                    if x < v[b][d]:
                        v[b][d] = x
        for _ in range(2, L + 1):
            nv = [[INF] * 8 for _ in range(8)]
            for b in range(8):
                for x in range(9):
                    d = max(x - 1, 0)
                    best = min(v[d][dc] for dc in range(max(0, 7 - b - x), 8))
                    if best < INF and x + best < nv[b][d]:
                        nv[b][d] = x + best
            v = nv
        return v

    _e1 = _arm_dp_table(1)
    _e2 = [[_arm_dp_table(2)[b][d] - 7 for d in range(8)] for b in range(8)]
    _e4 = [[_arm_dp_table(4)[b][d] - 8 for d in range(8)] for b in range(8)]

    def _conv(dp: list[int], erow: list[int]) -> list[int]:
        INF = 10**9
        ndp = [INF] * 8
        for s_val in range(8):
            if dp[s_val] >= INF:
                continue
            for d in range(8):
                if erow[d] >= INF:
                    continue
                ns = 7 if s_val + d >= 7 else s_val + d
                cand = dp[s_val] + erow[d]
                if cand < ndp[ns]:
                    ndp[ns] = cand
        return ndp

    def _phi_exact(b: int, n10: int, n1: int, n2: int) -> list[int]:
        dp = [0] + [10**9] * 7
        for _ in range(n10):
            dp = _conv(dp, _e1[b])
        for _ in range(n1):
            dp = _conv(dp, _e4[b])
        for _ in range(n2):
            dp = _conv(dp, _e2[b])
        # suffix min so entry[need] = min_{sum >= need}
        res = [10**9] * 8
        cur = 10**9
        for need in range(7, -1, -1):
            if dp[need] < cur:
                cur = dp[need]
            res[need] = cur
        return res

    mixed_arm_checks = 0
    for b in range(8):
        for m in range(7):
            for n2 in range(5):
                ref = _phi_exact(b, m, 0, n2)
                for n10 in range(m + 1):
                    n1 = m - n10
                    got = _phi_exact(b, n10, n1, n2)
                    assert got == ref, f"Mixed-arm mismatch b={b}, n10={n10}, n1={n1}, n2={n2}"
                    mixed_arm_checks += 8
    assert mixed_arm_checks == 8960

    # Lemma 4.2(2): 7,200 joint (p, q) shift checks across all 30 realizable (b, need) x 15 m x 16 n2
    joint_pq_checks = 0
    for b in range(8):
        cap_b = 7 if b == 0 else max(0, 6 - b)
        base_table = {(mc, n2c): _phi_exact(b, mc, 0, n2c) for mc in range(3) for n2c in range(4)}
        for m in range(15):
            for n2 in range(16):
                mc, n2c = min(m, 2), min(n2, 3)
                p_ex, q_ex = max(0, m - 2), max(0, n2 - 3)
                got = _phi_exact(b, m, 0, n2)
                shift = p_ex * (7 - b) + (q_ex if b == 0 else 0)
                for need in range(cap_b + 1):
                    assert got[need] == base_table[(mc, n2c)][need] + shift, (b, need, m, n2)
                    joint_pq_checks += 1
    assert joint_pq_checks == 7200

    # Theorem 4.3: 3,150 30-state reduced DP admissibility checks (including P=([],[]) -> 8)
    def _eval_dp30_admissible(profile: list[list[int]]) -> int:
        INF = 10**9
        aof, bof, eexc = cdata["AOF"], cdata["BOF"], cdata["EEXC"]
        D = [0 if aof[s] == 0 else INF for s in range(30)]
        for col in profile:
            B_c = 0
            m_c, n2_c = 0, 0
            for L in col:
                if L % 3 == 0:
                    B_c += 8 * (L // 3)
                elif L % 3 == 1:
                    B_c += 8 * (L // 3)
                    m_c += 1
                else:
                    B_c += 7 + 8 * ((L - 2) // 3)
                    n2_c += 1
            mc_idx = min(m_c, 2)
            n2c_idx = min(n2_c, 3)
            c_idx = mc_idx * 4 + n2c_idx
            p_ex, q_ex = max(0, m_c - 2), max(0, n2_c - 3)
            nD = [INF] * 30
            for s in range(30):
                if D[s] >= INF:
                    continue
                bs = bof[s]
                shift = p_ex * (7 - bs) + (q_ex if bs == 0 else 0)
                for t in range(30):
                    bt = bof[t]
                    cap_bt = 7 if bt == 0 else max(0, 6 - bt)
                    if aof[t] != min(bs, cap_bt):
                        continue
                    e_val = eexc[c_idx][s][t]
                    if e_val >= 900:
                        continue
                    cand = D[s] + B_c + e_val + shift
                    if cand < nD[t]:
                        nD[t] = cand
            D = nD
        return min(D[t] for t in range(30) if bof[t] == 0)

    assert _eval_dp30_admissible([[], []]) == generic_tree_dp_gamma([[], []]) == 8
    cols_pool = [[], [1], [2], [3], [4], [5], [1, 1], [1, 2], [2, 2], [1, 4, 2],
                 [1, 1, 1], [2, 2, 2, 2], [1, 1, 4, 2, 5], [3, 6, 1], [2, 2, 2]]
    dp30_checks = 0
    # 15 single-column + 225 two-column + 2910 three-column = 3,150 checks
    for c1 in cols_pool:
        assert _eval_dp30_admissible([c1]) == generic_tree_dp_gamma([c1])
        dp30_checks += 1
    for c1 in cols_pool:
        for c2 in cols_pool:
            assert _eval_dp30_admissible([c1, c2]) == generic_tree_dp_gamma([c1, c2])
            dp30_checks += 1
    for idx in range(2910):
        c1 = cols_pool[idx % 15]
        c2 = cols_pool[(idx // 15) % 15]
        c3 = cols_pool[(idx // 225) % 15]
        assert _eval_dp30_admissible([c1, c2, c3]) == generic_tree_dp_gamma([c1, c2, c3])
        dp30_checks += 1
    assert dp30_checks == 3150

    # Explicit gate assertions (so ALL_PASS genuinely certifies digests, histogram, and ranges)
    EXPECTED_CANONICAL_SHA = "55afc280304b904952555f68fb0b278c95acb14378782ab778c8a542b806b133"
    EXPECTED_FULL_SHA = "818319f0274da7de243c71977438e85cd38774227f9cd1cb000636bff2f685ec"
    EXPECTED_HIST = {1: 199, 2: 85, 3: 39, 4: 36, 5: 14, 6: 2, 7: 3}
    assert canonical_sha256 == EXPECTED_CANONICAL_SHA, f"Canonical SHA mismatch: {canonical_sha256}"
    assert full_tables_sha256 == EXPECTED_FULL_SHA, f"Full-tables SHA mismatch: {full_tables_sha256}"
    assert part1["l1_vs_l4_state_diffs"] == 35
    assert [min(v_counts), max(v_counts)] == [3, 105]
    assert max_v_positions == [(11, 15)], f"Expected unique max 105 at (11,15), got {max_v_positions}"
    gamma_range = [min(min(r) for r in cert_m), max(max(r) for r in cert_m)]
    assert gamma_range == [8, 355], f"Expected gamma range [8, 355], got {gamma_range}"
    assert hist == EXPECTED_HIST, f"Margin histogram mismatch: {hist}"
    assert len(v_counts) == 784

    summary = {
        "status": "ALL_PASS",
        "runtime_s": round(time.time() - t0, 3),
        "part1_arm_periodicity": part1,
        "eexc_first_principles": eexc_res,
        "realizable_need_pq_exchange_checks": exchange_checks,
        "mixed_arm_exchange_checks": mixed_arm_checks,
        "joint_pq_shift_checks": joint_pq_checks,
        "dp30_admissibility_checks": dp30_checks,
        "lean_eq_c_data": True,
        "canonical_init_fin_nmat_sha256_python_default_json": canonical_sha256,
        "full_tables_compact_json_sha256": full_tables_sha256,
        "empty_word_paired_min": empty_eval,
        "empty_word_paired_range": [min(paired_empty), max(paired_empty)],
        "brute_force_checks": len(bf_profiles),
        "single_arm_checks": single_checks,
        "multi_arm_checks": multi_checks,
        "extreme_long_and_joint_checks": len(extreme_profiles),
        "cert28_entries_verified": len(v_counts),
        "cert28_vertex_count_range": [min(v_counts), max(v_counts)],
        "cert28_gamma_range": [min(min(r) for r in cert_m), max(max(r) for r in cert_m)],
        "cert28_margin_histogram": {str(k): hist[k] for k in sorted(hist)},
    }
    print(json.dumps(summary, indent=2))
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
