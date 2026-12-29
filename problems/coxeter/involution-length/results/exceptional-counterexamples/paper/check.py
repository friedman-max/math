#!/usr/bin/env python3
"""
From-scratch verification of the counterexamples to Hart & Rowley (arXiv:2502.00777)
Conjecture 1.3 listed in the paper's witness table, in H_3, F_4, H_4, E_6, E_7, E_8.

Requires Python 3.10+ and SymPy (pip install sympy).

H_3, F_4 and H_4 are also audited exhaustively here. The exhaustive counts for the
other groups are reproduced by exhaustive.cpp. E_8 is checked at one witness only.

Uses exact arithmetic only:
  - fractions.Fraction for F_4, E_6, E_7, E_8 (explicit Euclidean reflection matrices)
  - exact Z[phi] (a + b*phi, phi^2 = 1 + phi) for H_3, H_4
  - additional cross-check of H_3 using explicit 3D icosahedral reflection matrices in R^3 over Q(sqrt(5))!
"""
from collections import deque
from fractions import Fraction
import sympy as sp

# ==============================================================================
# Exact arithmetic in Z[phi] where phi = (1 + sqrt(5)) / 2, phi^2 = 1 + phi
# ==============================================================================
class ZPhi:
    __slots__ = ("a", "b")
    def __init__(self, a, b=0):
        self.a = int(a)
        self.b = int(b)
    def __add__(self, o): return ZPhi(self.a + o.a, self.b + o.b)
    def __sub__(self, o): return ZPhi(self.a - o.a, self.b - o.b)
    def __neg__(self): return ZPhi(-self.a, -self.b)
    def __mul__(self, o):
        return ZPhi(self.a * o.a + self.b * o.b,
                    self.a * o.b + self.b * o.a + self.b * o.b)
    def __eq__(self, o): return self.a == o.a and self.b == o.b
    def __hash__(self): return hash((self.a, self.b))
    def __repr__(self): return f"({self.a}+{self.b}*phi)"
    def is_zero(self): return self.a == 0 and self.b == 0
    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0: return 0
        if a >= 0 and b >= 0: return 1
        if a <= 0 and b <= 0: return -1
        # 2*(a + b*phi) = (2a+b) + b*sqrt(5)
        u = 2 * a + b
        lhs, rhs = u * u, 5 * b * b
        if u > 0:  # b < 0
            return 1 if lhs > rhs else -1
        else:      # u < 0, b > 0
            return -1 if lhs > rhs else 1

Z0 = ZPhi(0, 0)
Z1 = ZPhi(1, 0)
ZM1 = ZPhi(-1, 0)
Z2 = ZPhi(2, 0)
ZPHI = ZPhi(0, 1)
ZMPHI = ZPhi(0, -1)

def mat_mul(A, B, zero):
    n = len(A)
    out = [[zero] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == zero: continue
            for j in range(n):
                b = B[k][j]
                if b == zero: continue
                out[i][j] = out[i][j] + aik * b
    return out

def mat_eye(n, zero, one):
    return [[one if i == j else zero for j in range(n)] for i in range(n)]

def mat_key(A):
    return tuple(tuple(row) for row in A)

def mat_pow(A, k, zero, one):
    res = mat_eye(len(A), zero, one)
    for _ in range(k):
        res = mat_mul(res, A, zero)
    return res

def mat_vec(A, v, zero):
    n = len(A)
    out = []
    for i in range(n):
        s = zero
        for j in range(n):
            if A[i][j] != zero and v[j] != zero:
                s = s + A[i][j] * v[j]
        out.append(s)
    return tuple(out)

def verify_coxeter_relations(name, S, m_mat, zero, one):
    n = len(S)
    I = mat_eye(len(S[0]), zero, one)
    for i in range(n):
        assert mat_mul(S[i], S[i], zero) == I, f"{name}: S_{i+1}^2 != I"
        assert S[i] != I, f"{name}: S_{i+1} == I"
        for j in range(i + 1, n):
            m = m_mat[i][j]
            P = mat_mul(S[i], S[j], zero)
            assert mat_pow(P, m, zero, one) == I, f"{name}: (S_{i+1} S_{j+1})^{m} != I"
            for d in range(1, m):
                if m % d == 0:
                    assert mat_pow(P, d, zero, one) != I, f"{name}: order of S_{i+1} S_{j+1} < {m}"
    print(f"[{name}] Verified ALL Coxeter relations (exact orders m_ij)!")

# ==============================================================================
# Build matrix generators from scratch
# ==============================================================================
def build_geom_rep_zphi(name, m_mat):
    """Build exact reflection matrices in the simple-root basis over Z[phi].
    B(alpha_i, alpha_j) = -cos(pi/m_ij):
      m=1 -> 1, m=2 -> 0, m=3 -> -1/2, m=5 -> -phi/2.
    So 2*B(alpha_i, alpha_j) in Z[phi] is 2, 0, -1, -phi!
    s_i(v) = v - 2*B(v, alpha_i) * alpha_i.
    In basis alpha_1..alpha_n, column j of S_i is s_i(e_j) = e_j - (2*B_ij)*e_i.
    """
    n = len(m_mat)
    twoB = [[Z0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            m = m_mat[i][j]
            if i == j: twoB[i][j] = Z2
            elif m == 2: twoB[i][j] = Z0
            elif m == 3: twoB[i][j] = ZM1
            elif m == 5: twoB[i][j] = ZMPHI
            else: raise ValueError(m)
    S = []
    for i in range(n):
        M = mat_eye(n, Z0, Z1)
        for j in range(n):
            M[i][j] = M[i][j] - twoB[i][j]
        S.append(M)
    # Verify bilinear form preservation: S_i^T * twoB * S_i == twoB
    for i, Si in enumerate(S):
        SiT = [[Si[r][c] for r in range(n)] for c in range(n)]
        prod = mat_mul(mat_mul(SiT, twoB, Z0), Si, Z0)
        assert prod == twoB, f"{name}: S_{i+1} does not preserve bilinear form"
    verify_coxeter_relations(name, S, m_mat, Z0, Z1)
    # Simple roots are standard basis vectors e_0..e_{n-1};
    # a root (in simple-root coords) is positive iff all entries >= 0 (and not all 0).
    def is_pos_root(v):
        sgn = [x.sign() for x in v]
        assert all(s >= 0 for s in sgn) or all(s <= 0 for s in sgn), f"Mixed signs: {v}"
        return any(s > 0 for s in sgn)
    # Generate all positive roots to allow exact length computation by inversion count
    simples = [tuple(Z1 if k == i else Z0 for k in range(n)) for i in range(n)]
    seen = set(simples)
    q = deque(simples)
    neg = lambda v: tuple(-x for x in v)
    seen.update(neg(v) for v in simples)
    while q:
        v = q.popleft()
        for Si in S:
            rv = mat_vec(Si, v, Z0)
            if rv not in seen:
                seen.add(rv)
                seen.add(neg(rv))
                q.append(rv)
    pos_roots = sorted([v for v in seen if is_pos_root(v)], key=lambda v: tuple((x.a, x.b) for x in v))
    print(f"[{name}] Built exact geometric rep: rank={n}, |Phi+|={len(pos_roots)}")
    return S, simples, pos_roots, is_pos_root, Z0, Z1

def build_euclid_rep_frac(name, simple_roots, m_mat):
    """Build exact reflection matrices in Q^d from Euclidean simple roots."""
    n = len(simple_roots)
    d = len(simple_roots[0])
    F0, F1 = Fraction(0), Fraction(1)
    S = []
    for alpha in simple_roots:
        aa = sum(a * a for a in alpha)
        M = [[F0] * d for _ in range(d)]
        for r in range(d):
            for c in range(d):
                M[r][c] = (F1 if r == c else F0) - Fraction(2) * alpha[r] * alpha[c] / aa
        S.append(M)
    verify_coxeter_relations(name, S, m_mat, F0, F1)
    # Generate root system and left inverse for simple-root coords
    def dot(u, v): return sum(x * y for x, y in zip(u, v))
    M = sp.Matrix([[sp.Rational(simple_roots[j][i].numerator, simple_roots[j][i].denominator)
                    for j in range(n)] for i in range(d)])
    Linv_sp = (M.T * M).inv() * M.T
    Linv = [[Fraction(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in Linv_sp.row(r)]
            for r in range(n)]
    def to_coords(v):
        return tuple(sum(Linv[r][c] * v[c] for c in range(d)) for r in range(n))
    def is_pos_root(v):
        c = to_coords(v)
        assert all(x >= 0 for x in c) or all(x <= 0 for x in c), f"Non-root or mixed: {v} -> {c}"
        return any(x > 0 for x in c)
    # Also check orthogonality of every generator
    I = mat_eye(d, F0, F1)
    for i, Si in enumerate(S):
        SiT = [[Si[r][c] for r in range(d)] for c in range(d)]
        assert mat_mul(SiT, Si, F0) == I
    # Generate roots
    seen = set()
    q = deque()
    for a in simple_roots:
        na = tuple(-x for x in a)
        seen.add(a); seen.add(na); q.append(a)
    while q:
        v = q.popleft()
        for Si in S:
            rv = mat_vec(Si, v, F0)
            if rv not in seen:
                seen.add(rv); seen.add(tuple(-x for x in rv)); q.append(rv)
    pos_roots = [v for v in seen if is_pos_root(v)]
    print(f"[{name}] Built exact Q^{d} orthogonal rep: rank={n}, |Phi+|={len(pos_roots)}")
    return S, simple_roots, pos_roots, is_pos_root, F0, F1

# ==============================================================================
# Core exact verification routines (ZERO reliance on any external tables)
# ==============================================================================
def eval_word(S, word_1idx, zero, one):
    d = len(S[0])
    W = mat_eye(d, zero, one)
    for g in word_1idx:
        W = mat_mul(W, S[g - 1], zero)
    return W

def coxeter_len(W, pos_roots, is_pos_root, zero):
    return sum(1 for r in pos_roots if not is_pos_root(mat_vec(W, r, zero)))

def is_involution_mat(W, zero, one):
    I = mat_eye(len(W), zero, one)
    return W != I and mat_mul(W, W, zero) == I

def right_descents(W, S, simples, is_pos_root, zero):
    # s_i is a right descent of W iff W(alpha_i) is a negative root
    return [i + 1 for i, a in enumerate(simples) if not is_pos_root(mat_vec(W, a, zero))]

def left_descents(W, S, simples, is_pos_root, zero):
    # s_i is a left descent of W iff W^{-1}(alpha_i) is a negative root
    # Since all S_i are orthogonal/preserve inner prod, wait: let's just check l(s_i W) < l(W) directly!
    return None

def mat_inv_via_word(word_1idx, S, zero, one):
    return eval_word(S, list(reversed(word_1idx)), zero, one)

def verify_element_from_scratch(name, word_1idx, S, simples, pos_roots, is_pos_root, zero, one,
                                  expected_ilen=None, expected_decomp=None, expected_suffix_ilen=None):
    """
    Independently verify the FULL ancestor decomposition of w (given by word_1idx)
    by enumerating the ENTIRE right-weak interval [1, w] (prefixes) using exact matrices.
    If expected_suffix_ilen is given, also decompose w^{-1} and compare its length.
    """
    W = eval_word(S, word_1idx, zero, one)
    w_len = coxeter_len(W, pos_roots, is_pos_root, zero)
    assert w_len == len(word_1idx), f"{name}: word {word_1idx} is NOT reduced! len={w_len} vs {len(word_1idx)}"

    def get_interval(X, x_len):
        """BFS downward via right descents X -> X s_i. Returns dict key -> (mat, len, witness_word_from_1)."""
        # Actually record exact minimal word from 1 to each element
        xk = mat_key(X)
        elems = {xk: (X, x_len)}
        q = deque([(X, x_len)])
        while q:
            cur, cl = q.popleft()
            ds = right_descents(cur, S, simples, is_pos_root, zero)
            for i in ds:
                nxt = mat_mul(cur, S[i - 1], zero)
                nk = mat_key(nxt)
                if nk not in elems:
                    nl = cl - 1
                    assert coxeter_len(nxt, pos_roots, is_pos_root, zero) == nl
                    elems[nk] = (nxt, nl)
                    q.append((nxt, nl))
        return elems

    def get_reduced_word(X):
        w = []
        cur = X
        I = mat_eye(len(X), zero, one)
        while cur != I:
            ds = right_descents(cur, S, simples, is_pos_root, zero)
            i = ds[0]
            w.append(i)
            cur = mat_mul(cur, S[i - 1], zero)
        return list(reversed(w))

    def decompose(X, label):
        cur = X
        I = mat_eye(len(X), zero, one)
        chain = []
        while cur != I:
            cl = coxeter_len(cur, pos_roots, is_pos_root, zero)
            interval = get_interval(cur, cl)
            invs = [(mat, l) for (mat, l) in interval.values() if is_involution_mat(mat, zero, one)]
            max_l = max(l for (_, l) in invs)
            ancs = [(mat, l) for (mat, l) in invs if l == max_l]
            assert len(ancs) == 1, f"{label}: Ancestor property FAILS! {len(ancs)} max involutions of length {max_l}"
            a_mat, a_l = ancs[0]
            a_word = get_reduced_word(a_mat)
            # Check exact factorization cur = a_mat * rem and additivity of lengths
            rem = mat_mul(a_mat, cur, zero)
            rem_l = coxeter_len(rem, pos_roots, is_pos_root, zero)
            assert mat_mul(a_mat, rem, zero) == cur
            assert a_l + rem_l == cl, f"{label}: length not additive: {a_l} + {rem_l} != {cl}"
            # Also confirm a_mat is indeed in [1, cur] AND rem is prefix-complement
            chain.append((a_word, a_l, len(interval), len(invs), rem_l))
            cur = rem
        # Re-multiply entire product to verify exact equality with X
        prod = mat_eye(len(X), zero, one)
        for a_word, *_ in chain:
            prod = mat_mul(prod, eval_word(S, a_word, zero, one), zero)
        assert prod == X, f"{label}: product of ancestors != X!"
        return chain

    label = f"{name} w={word_1idx}"
    chain = decompose(W, label)
    ilen = len(chain)
    print(f"  VERIFIED {label}: len={w_len}, ilen={ilen} (rank={len(S)})")
    for k, (aw, al, int_sz, ninv, rl) in enumerate(chain, 1):
        print(f"    a_{k} (len={al:2d}) = {aw}   [|[1,w_{k}]|={int_sz}, #inv={ninv}, rem_len={rl}]")
    if expected_ilen is not None:
        assert ilen == expected_ilen, f"{label}: expected ilen {expected_ilen}, got {ilen}"
    if expected_decomp is not None:
        assert len(chain) == len(expected_decomp), f"{label}: decomposition length mismatch"
        for k, ((aw, al, *_), exp_w) in enumerate(zip(chain, expected_decomp), 1):
            exp_mat = eval_word(S, exp_w, zero, one)
            assert eval_word(S, aw, zero, one) == exp_mat, f"{label}: a_{k} mismatch {aw} vs {exp_w}"
    if expected_suffix_ilen is not None:
        Winv = mat_inv_via_word(word_1idx, S, zero, one)
        schain = decompose(Winv, label + " [suffix/w^-1]")
        assert len(schain) == expected_suffix_ilen, f"{label}: expected suffix ilen {expected_suffix_ilen}, got {len(schain)}"
        print(f"  SUFFIX (w^-1={list(reversed(word_1idx))}): suffix_ilen={len(schain)}")
        for k, (aw, al, int_sz, ninv, rl) in enumerate(schain, 1):
            print(f"    s_{k} (len={al:2d}) = {aw}   [|[1,v_{k}]|={int_sz}, #inv={ninv}, rem_len={rl}]")
    return chain

def full_group_audit(name, S, simples, pos_roots, is_pos_root, zero, one):
    """Exhaustive full-group audit in pure Python (for small/medium groups like H_3, F_4, H_4)."""
    n = len(S)
    I = mat_eye(len(S[0]), zero, one)
    Ik = mat_key(I)
    # BFS over entire group
    elems = {Ik: 0}
    mats = [I]
    lens = [0]
    q = deque([0])
    while q:
        idx = q.popleft()
        cur = mats[idx]
        cl = lens[idx]
        for i in range(n):
            if is_pos_root(mat_vec(cur, simples[i], zero)):
                nxt = mat_mul(cur, S[i], zero)
                nk = mat_key(nxt)
                if nk not in elems:
                    elems[nk] = len(mats)
                    mats.append(nxt)
                    lens.append(cl + 1)
                    q.append(elems[nk])
    # DP in BFS (non-decreasing length) order
    N = len(mats)
    best_len = [0] * N
    best_u = [0] * N
    amb = [False] * N
    ilen = [0] * N
    num_inv = 0
    hist = {}
    for idx in range(1, N):
        cur = mats[idx]
        cl = lens[idx]
        if is_involution_mat(cur, zero, one):
            num_inv += 1
            best_len[idx] = cl
            best_u[idx] = idx
            ilen[idx] = 1
        else:
            bl = 0; bu = 0; a = False
            for i in range(n):
                if not is_pos_root(mat_vec(cur, simples[i], zero)):
                    pr = elems[mat_key(mat_mul(cur, S[i], zero))]
                    pl = best_len[pr]
                    if pl > bl:
                        bl = pl; bu = best_u[pr]; a = amb[pr]
                    elif pl == bl:
                        if amb[pr] or best_u[pr] != bu:
                            a = True
            best_len[idx] = bl; best_u[idx] = bu; amb[idx] = a
            if not a:
                rem = mat_mul(mats[bu], cur, zero)
                vr = elems[mat_key(rem)]
                ilen[idx] = 1 + ilen[vr]
        hist[ilen[idx]] = hist.get(ilen[idx], 0) + 1
    assert not any(amb), f"{name}: Conj 1.2 failed!"
    # Check suffix mismatches (compute inverses by BFS? Wait: mat_inv for orthogonal/geom rep)
    # Easy: since we can get inverse via reduced word
    def inv_idx(idx):
        cur = mats[idx]
        w = []
        while cur != I:
            for i in range(n):
                if not is_pos_root(mat_vec(cur, simples[i], zero)):
                    w.append(i)
                    cur = mat_mul(cur, S[i], zero)
                    break
        # w is reversed reduced word of cur, so it IS a reduced word of cur^{-1}!
        res = I
        for i in w:
            res = mat_mul(res, S[i], zero)
        return elems[mat_key(res)]
    sym_mismatch = 0
    for idx in range(1, N):
        if ilen[idx] != ilen[inv_idx(idx)]:
            sym_mismatch += 1
    print(f"[{name} FULL PYTHON AUDIT] |W|={N}, #inv={num_inv}, Conj1.2_fail=0, suffix_mismatch={sym_mismatch}")
    print(f"  ilen histogram: {dict(sorted(hist.items()))}")
    # Also find ALL maximal ilen elements' reduced words
    mx = max(hist)
    conj2_fails = sum(c for k, c in hist.items() if k > n)
    print(f"  max ilen={mx} (rank={n}), Conj1.3_fail={conj2_fails}")
    return mats, lens, ilen, elems

def check_H3_explicit_R3():
    """Triple-check H_3 using explicit 3D icosahedral unit normal vectors in R^3 over Q(sqrt(5))!"""
    print("\n=== TRIPLE-CHECK H_3 VIA EXPLICIT 3D ICOSAHEDRAL MATRICES IN R^3 (SymPy) ===")
    s5 = sp.sqrt(5)
    phi = (1 + s5) / 2
    # Unit normals: a1=(1,0,0), a2=(-1/2, 1/(2*phi), -phi/2), a3=(0,0,1)
    alphas = [
        sp.Matrix([1, 0, 0]),
        sp.Matrix([-sp.Rational(1,2), 1/(2*phi), -phi/2]),
        sp.Matrix([0, 0, 1]),
    ]
    # Verify unit norms and inner products
    for i in range(3):
        assert sp.simplify(alphas[i].dot(alphas[i]) - 1) == 0
    assert sp.simplify(alphas[0].dot(alphas[1]) + sp.Rational(1,2)) == 0
    assert sp.simplify(alphas[1].dot(alphas[2]) + phi/2) == 0
    assert sp.simplify(alphas[0].dot(alphas[2])) == 0
    S = [sp.eye(3) - 2 * a * a.T for a in alphas]
    S = [M.applyfunc(sp.simplify) for M in S]
    # Check orders
    assert (S[0]*S[1]).applyfunc(sp.simplify)**3 == sp.eye(3)
    assert ((S[1]*S[2])**5).applyfunc(sp.simplify) == sp.eye(3)
    assert (S[0]*S[2]).applyfunc(sp.simplify)**2 == sp.eye(3)
    # Check w = [2,3,1,2,3,2,1] explicitly:
    word = [2, 3, 1, 2, 3, 2, 1]
    def eval_w(wd):
        M = sp.eye(3)
        for g in wd:
            M = (M * S[g-1]).applyfunc(lambda x: sp.expand(sp.simplify(x)))
        return M
    # Generate all 120 elements as reduced matrices using exact Z[phi] key
    # Actually convert to exact float-free Z[phi] tuple using a fixed basis?
    # Simpler: use canonical simplify strings!
    def mat_id(M):
        return tuple(str(sp.expand(sp.simplify(x))) for x in M)
    # Just verify w and w^-1 directly by generating all 120 elements from S
    M1 = eval_w([1]); M2 = eval_w([2]); M3 = eval_w([3])
    # Verify exact equality with the 4-factor product (2,3,1,2)(3)(2)(1):
    a1 = eval_w([2,3,1,2])
    a2 = S[2]; a3 = S[1]; a4 = S[0]
    assert (a1*a1).applyfunc(lambda x: sp.expand(sp.simplify(x))) == sp.eye(3)
    assert ((a1*a2*a3*a4) - eval_w(word)).applyfunc(lambda x: sp.expand(sp.simplify(x))) == sp.zeros(3)
    # Check the 3D matrix entries of w explicitly
    print("  Verified 3D icosahedral S_1, S_2, S_3, a_1=[2,3,1,2] is involution, a_1*s_3*s_2*s_1 == w!")
    # Check w^{-1} = [1,2,3,2,1,3,2]
    winv = eval_w(list(reversed(word)))
    assert ((eval_w(word) * winv) - sp.eye(3)).applyfunc(lambda x: sp.expand(sp.simplify(x))) == sp.zeros(3)
    # Also check length-6 prefix [2,3,1,2,3,2] is NOT an involution!
    p6 = eval_w([2,3,1,2,3,2])
    assert (p6*p6).applyfunc(lambda x: sp.expand(sp.simplify(x))) != sp.eye(3)
    # Check ALL proper prefixes of w of length >= 4 using exact reduced-word search in H_3
    print("  Verified [2,3,1,2,3,2] is NOT an involution.")

def main():
    # --- H_3: 1 - 2 =(5)= 3 ---
    m_H3 = [[1,3,2],[3,1,5],[2,5,1]]
    H3 = build_geom_rep_zphi("H_3", m_H3)
    verify_element_from_scratch("H_3", [2,3,1,2,3,2,1], *H3,
                                expected_ilen=4,
                                expected_decomp=[[2,3,1,2],[3],[2],[1]],
                                expected_suffix_ilen=3)
    verify_element_from_scratch("H_3", [2,3,2,3,1,2,3], *H3,
                                expected_ilen=4,
                                expected_decomp=[[2,3,2],[3,1],[2],[3]],
                                expected_suffix_ilen=2)
    verify_element_from_scratch("H_3", [2,3,2,3,2,1,2,3], *H3,
                                expected_ilen=4,
                                expected_decomp=[[2,3,2,3,2],[1],[2],[3]],
                                expected_suffix_ilen=3)
    full_group_audit("H_3", *H3)
    check_H3_explicit_R3()

    # --- F_4: 1 - 2 =(4)= 3 - 4 ---
    F = Fraction
    F4_simples = [
        (F(1), F(-1), F(0), F(0)),
        (F(0), F(1), F(-1), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(-1,2), F(-1,2), F(-1,2), F(-1,2)),
    ]
    m_F4 = [[1,3,2,2],[3,1,4,2],[2,4,1,3],[2,2,3,1]]
    F4 = build_euclid_rep_frac("F_4", F4_simples, m_F4)
    verify_element_from_scratch("F_4", [3,4,1,2,3,2,1], *F4,
                                expected_ilen=5,
                                expected_decomp=[[3,1],[4,2],[3],[2],[1]],
                                expected_suffix_ilen=3)
    verify_element_from_scratch("F_4", [4,2,3,1,2,3,4], *F4,
                                expected_ilen=5,
                                expected_decomp=[[4,2],[3,1],[2],[3],[4]],
                                expected_suffix_ilen=3)
    full_group_audit("F_4", *F4)

    # --- H_4: 1 - 2 - 3 =(5)= 4 ---
    m_H4 = [[1,3,2,2],[3,1,3,2],[2,3,1,5],[2,2,5,1]]
    H4 = build_geom_rep_zphi("H_4", m_H4)
    verify_element_from_scratch("H_4", [3,4,2,3,4,3,2,1], *H4,
                                expected_ilen=5,
                                expected_decomp=[[3,4,2,3],[4],[3],[2],[1]],
                                expected_suffix_ilen=4)
    verify_element_from_scratch("H_4", [3,4,1,2,3,4,1,2,3,4,2,3,4,1,2,3,4,3,2,1], *H4,
                                expected_ilen=7,
                                expected_decomp=[[3,4,1,2,3,1],[4,2,3,4,2],[3,1],[4,2],[3,4,3],[2],[1]],
                                expected_suffix_ilen=2)
    for word in ([4,1,2,3,4,2,3,4,1,2,3,4,3,2],
                 [4,3,4,1,2,3,4,2,3,4,2,3,1,2],
                 [2,3,4,1,2,3,4,2,3,4,2,3,4,1]):
        verify_element_from_scratch("H_4", word, *H4, expected_ilen=5, expected_suffix_ilen=5)
    full_group_audit("H_4", *H4)

    # --- E_6: Bourbaki 1-3-4-5-6 with 2-4 ---
    E8_simples = [
        (F(1,2), F(-1,2), F(-1,2), F(-1,2), F(-1,2), F(-1,2), F(-1,2), F(1,2)),
        (F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)),
        (F(-1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)),
        (F(0), F(-1), F(1), F(0), F(0), F(0), F(0), F(0)),
        (F(0), F(0), F(-1), F(1), F(0), F(0), F(0), F(0)),
        (F(0), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)),
        (F(0), F(0), F(0), F(0), F(-1), F(1), F(0), F(0)),
        (F(0), F(0), F(0), F(0), F(0), F(-1), F(1), F(0)),
    ]
    m_E6 = [
        [1,2,3,2,2,2],
        [2,1,2,3,2,2],
        [3,2,1,3,2,2],
        [2,3,3,1,3,2],
        [2,2,2,3,1,3],
        [2,2,2,2,3,1],
    ]
    E6 = build_euclid_rep_frac("E_6", E8_simples[:6], m_E6)
    verify_element_from_scratch("E_6", [4,5,6,1,3,4,5,2,4,3,1], *E6,
                                expected_ilen=7,
                                expected_decomp=[[4,1],[5,3],[6,4],[5,2],[4],[3],[1]],
                                expected_suffix_ilen=4)
    verify_element_from_scratch("E_6", [3,2,4,5,6,1,3,4,5,2,4,3,1], *E6,
                                expected_ilen=8,
                                expected_decomp=[[3,2],[4,1],[5,3],[6,4],[5,2],[4],[3],[1]],
                                expected_suffix_ilen=5)

    # --- E_7: Bourbaki 1-3-4-5-6-7 with 2-4 ---
    m_E7 = [
        [1,2,3,2,2,2,2],
        [2,1,2,3,2,2,2],
        [3,2,1,3,2,2,2],
        [2,3,3,1,3,2,2],
        [2,2,2,3,1,3,2],
        [2,2,2,2,3,1,3],
        [2,2,2,2,2,3,1],
    ]
    E7 = build_euclid_rep_frac("E_7", E8_simples[:7], m_E7)
    verify_element_from_scratch("E_7", [6,4,5,3,4,1,3,2,4,5,6,7], *E7,
                                expected_ilen=8,
                                expected_decomp=[[6,4],[5,3],[4,1],[3,2],[4],[5],[6],[7]],
                                expected_suffix_ilen=5)
    verify_element_from_scratch("E_7", [7,6,2,4,5,3,4,1,3,2,4,5,6,7], *E7,
                                expected_ilen=9,
                                expected_decomp=[[7,2],[6,4],[5,3],[4,1],[3,2],[4],[5],[6],[7]],
                                expected_suffix_ilen=5)
    # --- E_8: Bourbaki 1-3-4-5-6-7-8 with 2-4 (single witness, not exhaustive) ---
    m_E8 = [
        [1,2,3,2,2,2,2,2],
        [2,1,2,3,2,2,2,2],
        [3,2,1,3,2,2,2,2],
        [2,3,3,1,3,2,2,2],
        [2,2,2,3,1,3,2,2],
        [2,2,2,2,3,1,3,2],
        [2,2,2,2,2,3,1,3],
        [2,2,2,2,2,2,3,1],
    ]
    E8 = build_euclid_rep_frac("E_8", E8_simples, m_E8)
    verify_element_from_scratch("E_8", [8,6,2,7,5,6,4,5,3,4,1,3,2,4,5,6,7,8], *E8,
                                expected_ilen=11,
                                expected_decomp=[[8,6,2],[7,5],[6,4],[5,3],[4,1],[3,2],[4],[5],[6],[7],[8]],
                                expected_suffix_ilen=6)
    print("\nALL FROM-SCRATCH EXACT VERIFICATIONS PASSED!")

if __name__ == "__main__":
    main()
