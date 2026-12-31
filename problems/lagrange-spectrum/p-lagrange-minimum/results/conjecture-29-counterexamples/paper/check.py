#!/usr/bin/env python3
"""
Exact, zero-float verifier for the disproof of Conjecture 29 of
Dong, Dupont, O'Dorney, and Waitkus, "Raney Transducers and the Lowest Point
of the n-Lagrange Spectrum", Integers 25 (2025), Paper A47. (The same
conjecture is Conjecture 8.2 in the preprint arXiv:2409.15480v1.)

Verifies all three assertions of Conjecture 29 fail simultaneously at
p = 25357, p = 27827, and p = 43613 via exact Algorithm 21 execution.
With --p9173 it also checks, the same way, that p = 9173 is NOT a
counterexample (one pair of mutually reversed periods, lambda(xi) = lambda(p xi)).
Requires only the Python 3.10+ standard library.
"""
import math
import sys
import time
from collections import deque
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def mm(X, Y):
    return (
        X[0] * Y[0] + X[1] * Y[2],
        X[0] * Y[1] + X[1] * Y[3],
        X[2] * Y[0] + X[3] * Y[2],
        X[2] * Y[1] + X[3] * Y[3],
    )


def det2(X) -> int:
    return X[0] * X[3] - X[1] * X[2]


def lr_mat(s: str):
    a, b, c, d = 1, 0, 0, 1
    for ch in s:
        if ch == "L":
            a, b, c, d = a + b, b, c + d, d
        else:
            a, b, c, d = a, a + b, c, c + d
    assert a * d - b * c == 1
    return (a, b, c, d)


def sl2_factor(M0, p: int):
    """Return U, Q in SL_2(Z) with U * diag(p, 1) * Q == M0 (prime p)."""
    a, b, c, d = M0
    assert det2(M0) == p

    def egcd(x, y):
        if y == 0:
            return x, 1, 0
        g, s, t = egcd(y, x % y)
        return g, t, s - (x // y) * t

    g, x, y = egcd(a, c)
    assert g == 1
    Uinv = (x, y, -c, a)
    T = mm(Uinv, M0)
    Qinv = (1, -T[1], 0, 1)
    Uinv2 = mm((0, -1, 1, 0), Uinv)
    Qinv2 = mm(Qinv, (0, 1, -1, 0))
    assert mm(Uinv2, mm(M0, Qinv2)) == (p, 0, 0, 1)
    U = (Uinv2[3], -Uinv2[1], -Uinv2[2], Uinv2[0])
    Q = (Qinv2[3], -Qinv2[1], -Qinv2[2], Qinv2[0])
    assert det2(U) == 1 and det2(Q) == 1
    assert mm(U, mm((p, 0, 0, 1), Q)) == M0
    return U, Q


def enum_db(p: int):
    nodes = []
    for u in range(1, p + 1):
        for v in range(1, p // u + 1):
            if math.gcd(u, v) != 1:
                continue
            rem = p - u * v
            m = u + v
            s = (rem * pow(v, -1, m)) % m
            if s == v:
                continue
            if s > v:
                s -= m
            c = (rem - s * v) // m
            b = c + s
            if b >= 0 and c >= 0:
                a, d = b + u, c + v
                assert a * d - b * c == p
                assert a > b >= 0 and d > c >= 0 and a > c and d > b
                nodes.append((a, b, c, d))
    assert len(nodes) == p and len(set(nodes)) == p
    return nodes


def build_maxrun_transducer(p: int, nodes, max_run: int = 2):
    node_id = {m: i for i, m in enumerate(nodes)}
    edges = []
    for u, (a0, b0, c0, d0) in enumerate(nodes):
        stack = [
            (a0 + b0, b0, c0 + d0, d0, "L", ""),
            (a0, a0 + b0, c0, c0 + d0, "R", ""),
        ]
        while stack:
            a, b, c, d, V, W = stack.pop()
            ok = True
            if len(V) > max_run and len(set(V[-(max_run + 1):])) == 1:
                continue
            while True:
                if a <= c:
                    c -= a
                    d -= b
                    W += "L"
                    if len(W) > max_run and len(set(W[-(max_run + 1):])) == 1:
                        ok = False
                        break
                elif b >= d:
                    a -= c
                    b -= d
                    W += "R"
                    if len(W) > max_run and len(set(W[-(max_run + 1):])) == 1:
                        ok = False
                        break
                else:
                    break
            if not ok:
                continue
            if a > b and c < d:
                v = node_id[(a, b, c, d)]
                assert mm(nodes[u], lr_mat(V)) == mm(lr_mat(W), nodes[v])
                edges.append((u, v, V, W))
            else:
                stack.append((a + b, b, c + d, d, V + "L", W))
                stack.append((a, a + b, c, c + d, V + "R", W))
    return edges


def lr_to_runs(s: str):
    runs = []
    cur, cnt = s[0], 1
    for ch in s[1:]:
        if ch == cur:
            cnt += 1
        else:
            runs.append(cnt)
            cur, cnt = ch, 1
    runs.append(cnt)
    return runs


def primitive_cf(s: str):
    runs = lr_to_runs(s)
    if len(runs) > 1 and s[0] == s[-1]:
        runs[0] += runs.pop()
    n = len(runs)
    for d in range(1, n // 2 + 1):
        if n % d == 0 and all(runs[i] == runs[i % d] for i in range(n)):
            runs = runs[:d]
            break
    n = len(runs)
    return min(tuple(runs[i:] + runs[:i]) for i in range(n))


def rev_canon(cf):
    r = cf[::-1]
    return min(r[i:] + r[:i] for i in range(len(r)))


def cf_eval_exact(terms):
    num, den = 0, 1
    for a in reversed(terms):
        num, den = den, a * den + num
    return num, den


def underline_lambda_exact(s: str) -> Fraction:
    runs = lr_to_runs(s)
    k = len(runs) - 1
    best_n, best_d = 0, 1
    for i in range(k + 1):
        a = runs[i]
        l_start = i & 1
        r_end = k - ((k - i) & 1) + 1
        ln, ld = cf_eval_exact(runs[l_start:i][::-1])
        rn, rd = cf_eval_exact(runs[i + 1:r_end])
        num = a * ld * rd + ln * rd + rn * ld
        den = ld * rd
        if num * best_d > best_n * den:
            best_n, best_d = num, den
    return Fraction(best_n, best_d)


def exact_frac_gt_sqrt(f: Fraction, D: int, C: int) -> bool:
    lhs = f.numerator * C
    return lhs > 0 and lhs * lhs > D * f.denominator * f.denominator


def periodic_lambda_exact(cf):
    ell = len(cf)
    mats = [(b, 1, 1, 0) for b in cf]
    pref = [(1, 0, 0, 1)]
    for m in mats:
        pref.append(mm(pref[-1], m))
    suff = [None] * (ell + 1)
    suff[ell] = (1, 0, 0, 1)
    for i in range(ell - 1, -1, -1):
        suff[i] = mm(mats[i], suff[i + 1])
    M = pref[ell]
    tr = M[0] + M[3]
    sign = -1 if (ell % 2 == 1) else 1
    Delta = tr * tr - 4 * sign
    C_min = min(suff[i][2] * pref[i][0] + suff[i][3] * pref[i][2] for i in range(ell))
    return Delta, C_min


def build_state_graph(p: int, edges, max_run: int = 2):
    K = 2 * max_run
    S = p * K * K
    s_edges = []
    out_adj = [[] for _ in range(S)]
    in_adj = [[] for _ in range(S)]

    e_info = []
    for u, v, V, W in edges:
        rV, rW = lr_to_runs(V), lr_to_runs(W)
        e_info.append((
            u, v,
            0 if V[0] == "L" else 1, rV[0],
            0 if V[-1] == "L" else 1, rV[-1], len(rV) == 1,
            0 if W[0] == "L" else 1, rW[0],
            0 if W[-1] == "L" else 1, rW[-1], len(rW) == 1,
        ))

    for ei, (u, v, fv, frv, lv, lrv, vmono, fw, frw, lw, lrw, wmono) in enumerate(e_info):
        for sv in range(K):
            plv, plrv = sv // max_run, (sv % max_run) + 1
            if fv == plv and plrv + frv > max_run:
                continue
            nlrv = (plrv + lrv) if (vmono and fv == plv) else lrv
            nsv = lv * max_run + nlrv - 1
            for sw in range(K):
                plw, plrw = sw // max_run, (sw % max_run) + 1
                if fw == plw and plrw + frw > max_run:
                    continue
                nlrw = (plrw + lrw) if (wmono and fw == plw) else lrw
                nsw = lw * max_run + nlrw - 1
                s = (u * K + sv) * K + sw
                ns = (v * K + nsv) * K + nsw
                sei = len(s_edges)
                s_edges.append((s, ns, ei))
                out_adj[s].append(sei)
                in_adj[ns].append(sei)

    outdeg = [len(out_adj[s]) for s in range(S)]
    indeg = [len(in_adj[s]) for s in range(S)]
    alive = [outdeg[s] > 0 and indeg[s] > 0 for s in range(S)]
    q = deque(s for s in range(S) if not alive[s])
    while q:
        s = q.popleft()
        for sei in in_adj[s]:
            pr = s_edges[sei][0]
            if alive[pr]:
                outdeg[pr] -= 1
                if outdeg[pr] == 0:
                    alive[pr] = False
                    q.append(pr)
        for sei in out_adj[s]:
            nx = s_edges[sei][1]
            if alive[nx]:
                indeg[nx] -= 1
                if indeg[nx] == 0:
                    alive[nx] = False
                    q.append(nx)

    alive_se = [(s, ns, ei) for (s, ns, ei) in s_edges if alive[s] and alive[ns]]
    return alive_se, sum(alive)


def verify_prime(p: int, alpha_D: int, alpha_C: int, counterexample: bool = True):
    t0 = time.time()
    assert is_prime(p)
    assert exact_frac_gt_sqrt(Fraction(7, 2), alpha_D, alpha_C)
    nodes = enum_db(p)
    edges = build_maxrun_transducer(p, nodes, max_run=2)
    alive_se, nalive = build_state_graph(p, edges, max_run=2)
    beta_path = Fraction(10, 1)

    good = {}
    for sei, (_, _, ei) in enumerate(alive_se):
        _, _, V, W = edges[ei]
        uV, uW = underline_lambda_exact(V), underline_lambda_exact(W)
        uM = uV if uV >= uW else uW
        if exact_frac_gt_sqrt(uM, alpha_D, alpha_C):
            if uM < beta_path:
                beta_path = uM
        else:
            good[(sei,)] = (V, W)

    for k in range(2, 80):
        by_pref = {}
        for pt in good:
            by_pref.setdefault(pt[:-1], []).append(pt[-1])
        new_good = {}
        for pt, (V, W) in good.items():
            end_s = alive_se[pt[-1]][1]
            last_list = by_pref.get(pt[1:])
            if not last_list:
                continue
            for sei2 in last_list:
                if alive_se[sei2][0] != end_s:
                    continue
                _, _, V2, W2 = edges[alive_se[sei2][2]]
                nV, nW = V + V2, W + W2
                uV, uW = underline_lambda_exact(nV), underline_lambda_exact(nW)
                uM = uV if uV >= uW else uW
                if exact_frac_gt_sqrt(uM, alpha_D, alpha_C):
                    if uM < beta_path:
                        beta_path = uM
                else:
                    new_good[pt + (sei2,)] = (nV, nW)
        prev_good, good = good, new_good
        assert good, f"No surviving paths for p={p} at k={k}"
        if k >= 4:
            for t in range(1, (k - 1) // 2):
                m = k - 2 * t - 1
                if m < 1:
                    continue
                ext = {}
                ok = True
                for pt in good:
                    ms, nx = pt[t:t + m], pt[t + m]
                    if ms in ext and ext[ms] != nx:
                        ok = False
                        break
                    ext[ms] = nx
                if ok:
                    cycles = set()
                    vis = set()
                    for ms in ext:
                        if ms in vis:
                            continue
                        seq, pos, cur = [], {}, ms
                        while cur in ext and cur not in vis:
                            if cur in pos:
                                cyc = tuple(ext[s] for s in seq[pos[cur]:])
                                cycles.add(min(cyc[i:] + cyc[:i] for i in range(len(cyc))))
                                break
                            pos[cur] = len(seq)
                            seq.append(cur)
                            cur = cur[1:] + (ext[cur],)
                        vis.update(seq)
                    results = []
                    for ce in sorted(cycles):
                        Va = "".join(edges[alive_se[sei][2]][2] for sei in ce)
                        Wa = "".join(edges[alive_se[sei][2]][3] for sei in ce)
                        cfV, cfW = primitive_cf(Va), primitive_cf(Wa)
                        DV, CV = periodic_lambda_exact(cfV)
                        DW, CW = periodic_lambda_exact(cfW)
                        fV, fW = Fraction(DV, CV * CV), Fraction(DW, CW * CW)
                        fM = fV if fV >= fW else fW
                        u0 = alive_se[ce[0]][0] // 16
                        M0 = nodes[u0]
                        assert mm(M0, lr_mat(Va)) == mm(lr_mat(Wa), M0)
                        U, Q = sl2_factor(M0, p)
                        results.append((fM, fV, fW, cfV, cfW, M0, U, Q))
                    results.sort(key=lambda x: x[0])
                    min_fM = results[0][0]
                    assert min_fM == Fraction(alpha_D, alpha_C * alpha_C)
                    assert all(r[0] == min_fM for r in results)
                    uniq = set()
                    relations = set()
                    for _, fV, fW, cfV, cfW, M0, U, Q in results:
                        if counterexample:
                            assert cfV != cfW and rev_canon(cfV) != cfW
                            assert fV != fW
                        else:
                            assert fV == fW
                            assert cfV == cfW or rev_canon(cfV) == cfW
                            relations.add("equal" if cfV == cfW else "reversal")
                        uniq.add(min(cfV, rev_canon(cfV)))
                        uniq.add(min(cfW, rev_canon(cfW)))
                    assert len(uniq) == (2 if counterexample else 1)
                    if not counterexample:
                        assert len(relations) == 1
                    print(
                        f"p={p}: {'PASS' if counterexample else 'CONJECTURE HOLDS (' + relations.pop() + ')'} ({time.time()-t0:.2f}s) | "
                        f"edges={len(edges)} alive=({nalive},{len(alive_se)}) | "
                        f"stop k={k} (m={m},t={t}) | cycles={len(results)} uniq={len(uniq)} | "
                        f"min_L^2={min_fM} | beta>={float(beta_path):.12f}"
                    )
                    return
    raise RuntimeError(f"Did not terminate for p={p}")


if __name__ == "__main__":
    verify_prime(25357, 9828221, 953)
    verify_prime(27827, 21394325, 1523)
    verify_prime(43613, 21394325, 1523)
    print("ALL 3 COUNTEREXAMPLES VERIFIED.")
    if "--p9173" in sys.argv[1:]:
        verify_prime(
            9173,
            45383352198248083066072023929452960527964830907077,
            2025994641681801310663429,
            counterexample=False,
        )
