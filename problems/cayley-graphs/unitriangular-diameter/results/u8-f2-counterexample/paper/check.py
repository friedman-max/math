"""Reproduce and verify the finite certificates and arithmetic identities
for U(8, Z/2Z) (diameter 34 vs OEIS A136184(8) = 37).

Standard library only; requires Python 3.10+.
The full 2^28-state BFS exhaustiveness check lives in audit_u8_full.c.
"""

from collections import deque
from fractions import Fraction

# Fundamental root transvections T_i = I + E_{i, i+1} (0 <= i <= 6) over F_2.
# Words are multiplied left-to-right: T_{w[0]} * T_{w[1]} * ... * T_{w[33]}.
ANTIPODES = [
    {
        "name": "A0",
        "col_hex": 0x01212002,
        "row_hex": 0x00280842,
        "ones": [(0, 2), (0, 7), (1, 6), (3, 5), (3, 7)],
        "word": [
            3, 4, 3, 2, 0, 1, 2, 3, 4, 5, 6, 4, 5, 3, 4, 2, 0,
            1, 2, 3, 4, 5, 6, 4, 5, 3, 1, 2, 1, 0, 1, 2, 1, 0,
        ],
    },
    {
        "name": "A1",
        "col_hex": 0x02211008,
        "row_hex": 0x01008844,
        "ones": [(0, 3), (0, 7), (1, 6), (2, 5), (4, 7)],
        "word": [
            5, 6, 4, 3, 2, 1, 2, 3, 4, 5, 3, 4, 3, 2, 3, 4, 0,
            1, 2, 3, 4, 5, 6, 5, 4, 3, 0, 1, 2, 3, 2, 0, 1, 0,
        ],
    },
    {
        "name": "A2",
        "col_hex": 0x04210140,
        "row_hex": 0x04004848,
        "ones": [(0, 4), (0, 7), (1, 6), (2, 4), (5, 7)],
        "word": [
            3, 4, 5, 4, 2, 3, 4, 5, 6, 5, 4, 2, 1, 2, 3, 4, 5,
            2, 1, 0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 4, 3, 2, 1, 0,
        ],
    },
]

# Exact layer counts a_0, ..., a_34 of U(8, Z/2Z) (printed by audit_u8_full.c).
GROWTH_U8 = [
    1, 7, 27, 82, 220, 545, 1276, 2846, 6102, 12705, 25730, 50582, 96777,
    180951, 330623, 588145, 1017005, 1714806, 2823470, 4519180, 6989066,
    10412393, 14936249, 20632592, 27323980, 34149083, 39161420, 39608146,
    33223065, 20777513, 8174206, 1566175, 108508, 1977, 3,
]

# Exact growth vectors for U(n, Z/2Z), n = 2..7 (printed by audit_u8_full.c).
GROWTH_SMALL = {
    2: [1, 1],
    3: [1, 2, 2, 2, 1],
    4: [1, 3, 5, 8, 11, 13, 13, 8, 2],
    5: [1, 4, 9, 18, 33, 56, 88, 122, 155, 190, 193, 122, 33],
    6: [
        1, 5, 14, 33, 71, 143, 273, 487, 823, 1344, 2074, 2941,
        3904, 4977, 5806, 5401, 3291, 1051, 127, 2,
    ],
    7: [
        1, 6, 20, 54, 131, 296, 635, 1294, 2528, 4792, 8774, 15400, 26054,
        42814, 67969, 102588, 146231, 199564, 261330, 317336, 338668,
        296006, 185618, 67990, 10610, 436, 7,
    ],
}

# OEIS A007982(1..9): non-Abelian metacyclic groups of order 2^n.
A007982 = {1: 0, 2: 0, 3: 2, 4: 5, 5: 9, 6: 15, 7: 22, 8: 32, 9: 43}


def mat_id(n: int = 8) -> list[list[int]]:
    return [[1 if r == c else 0 for c in range(n)] for r in range(n)]


def mat_mul_f2(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [
        [sum(A[r][k] & B[k][c] for k in range(n)) & 1 for c in range(n)]
        for r in range(n)
    ]


def transvection(i: int, n: int = 8) -> list[list[int]]:
    T = mat_id(n)
    T[i][i + 1] = 1
    return T


def eval_word(word: list[int], n: int = 8) -> list[list[int]]:
    M = mat_id(n)
    for i in word:
        M = mat_mul_f2(M, transvection(i, n))
    return M


def from_ones(ones: list[tuple[int, int]], n: int = 8) -> list[list[int]]:
    M = mat_id(n)
    for r, c in ones:
        M[r][c] = 1
    return M


def col_pack(M: list[list[int]]) -> int:
    n = len(M)
    x = 0
    for c in range(1, n):
        base = c * (c - 1) // 2
        for r in range(c):
            if M[r][c]:
                x |= 1 << (base + r)
    return x


def row_pack(M: list[list[int]]) -> int:
    n = len(M)
    x = 0
    for r in range(n):
        base = r * n - r * (r + 1) // 2
        for c in range(r + 1, n):
            if M[r][c]:
                x |= 1 << (base + (c - r - 1))
    return x


def anti_transpose(M: list[list[int]]) -> list[list[int]]:
    n = len(M)
    return [[M[n - 1 - c][n - 1 - r] for c in range(n)] for r in range(n)]


def is_upper_unitriangular(M: list[list[int]]) -> bool:
    n = len(M)
    for r in range(n):
        if M[r][r] != 1:
            return False
        for c in range(r):
            if M[r][c] != 0:
                return False
    return True


def coset_dist_formula(v: int, m: int) -> int:
    """Exact distance on U(m)_L \\ U(m+1) for last-column vector v in F_2^m.

    Bit i (0 <= i < m) represents coordinate v_i. Here m = n - 1.
    """
    if v == 0:
        return 0
    first_one = next(i for i in range(m) if (v >> i) & 1)
    wt = v.bit_count()
    return 2 * (m - first_one) - wt


def verify_coset_dist(max_n: int = 12) -> None:
    """Exhaustively check d_L(v) = 2(n - 1 - f) - wt(v) by BFS for n = 2..max_n."""
    for n in range(2, max_n + 1):
        m = n - 1
        N = 1 << m
        dist = [-1] * N
        dist[0] = 0
        q = deque([0])
        while q:
            u = q.popleft()
            d = dist[u]
            for i in range(m):
                # v_i ^= v_{i+1}, with v_m = 1
                bit_next = 1 if i == m - 1 else ((u >> (i + 1)) & 1)
                if bit_next:
                    v = u ^ (1 << i)
                    if dist[v] == -1:
                        dist[v] = d + 1
                        q.append(v)
        max_d = 0
        for v in range(N):
            assert dist[v] == coset_dist_formula(v, m), f"Mismatch at n={n}, v={v}"
            if dist[v] > max_d:
                max_d = dist[v]
        assert max_d == 2 * n - 3, f"Diameter mismatch at n={n}: {max_d}"
    print(f"Coset distance formula d_L(v) = 2(n-1-f)-wt(v): PASS (n=2..{max_n})")


def main() -> None:
    # 1. Verify generators are involutions
    I8 = mat_id(8)
    for i in range(7):
        T = transvection(i, 8)
        assert mat_mul_f2(T, T) == I8
        assert T != I8
    print("Generators T_0..T_6 are distinct non-identity involutions: PASS")

    # 2. Verify all 3 antipodes, lengths, encodings, involutions, and symmetries
    mats = []
    for entry in ANTIPODES:
        word = entry["word"]
        assert len(word) == 34
        M = eval_word(word, 8)
        expected = from_ones(entry["ones"], 8)
        assert M == expected, f"{entry['name']} word mismatch"
        assert is_upper_unitriangular(M)
        assert mat_mul_f2(M, M) == I8, f"{entry['name']} not an involution"
        assert M != I8
        assert col_pack(M) == entry["col_hex"], f"{entry['name']} col_hex mismatch"
        assert row_pack(M) == entry["row_hex"], f"{entry['name']} row_hex mismatch"
        mats.append(M)
        print(
            f"{entry['name']}: len={len(word)}, col=0x{col_pack(M):08x}, "
            f"row=0x{row_pack(M):08x}, involution=PASS"
        )

    assert mats[0] != mats[1] and mats[0] != mats[2] and mats[1] != mats[2]
    assert anti_transpose(mats[0]) == mats[2]
    assert anti_transpose(mats[2]) == mats[0]
    assert anti_transpose(mats[1]) == mats[1]
    print("Antipodes pairwise distinct; anti-transpose A0 <-> A2, A1 fixed: PASS")

    # 3. Verify OEIS A136184(1..9) and Hasler polynomial value at n = 8
    a136184 = {n: A007982[n] + n // 2 + 1 for n in range(1, 10)}
    expected_a136184 = {1: 1, 2: 2, 3: 4, 4: 8, 5: 12, 6: 19, 7: 26, 8: 37, 9: 48}
    assert a136184 == expected_a136184
    hasler_at_8 = Fraction(((8 + 48) * 8 - 168) * 8 + 424, 72)
    assert hasler_at_8 == 37
    print(f"A136184(1..9) = {[a136184[n] for n in range(1, 10)]}; gap at n=8: 34 != {a136184[8]}: PASS")

    # 4. Verify exact growth vectors and exact mean distance for n = 2..8
    for n, layers in GROWTH_SMALL.items():
        order = 1 << (n * (n - 1) // 2)
        assert sum(layers) == order, f"Sum mismatch at n={n}"
        mean = Fraction(sum(d * c for d, c in enumerate(layers)), order)
        print(f"U({n}, Z/2Z): |G|={order}, diam={len(layers)-1}, mean={float(mean):.6f}")

    assert len(GROWTH_U8) == 35
    order8 = 1 << 28
    assert sum(GROWTH_U8) == order8
    assert GROWTH_U8[-1] == 3
    mean8 = Fraction(sum(d * c for d, c in enumerate(GROWTH_U8)), order8)
    assert mean8 == Fraction(424306289, 16777216)
    print(
        f"U(8, Z/2Z): sum={order8} == 2^28, diam=34, antipodes=3, "
        f"mean={mean8} ({float(mean8):.10f}): PASS"
    )

    # 5. Exhaustively verify exact last-column coset distance formula for n = 2..12
    verify_coset_dist(12)
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
