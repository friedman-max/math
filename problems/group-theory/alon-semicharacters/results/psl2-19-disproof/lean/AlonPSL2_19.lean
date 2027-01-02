/-!
# Disproof of Gil Alon's Semicharacter Conjecture via `PSL(2, 19)`

**Conjecture disproved:** Gil Alon, *"Semicharacters of Groups"*,
*Communications in Algebra* **43**(5) (2015), pp. 1771–1783 (`arXiv:1112.6125v4`),
Conjecture 1.1: *"For any finite group G, |Ĝ| is divisible by |G|."*

**Counterexample:** `G = PSL(2, 19) = SL(2, 19) / {±I}`, a finite simple group of order
`3420 = 2² · 3² · 5 · 19`.

**What is formally proved here (standalone Lean 4.37.1, zero external libraries):**
1. Canonical matrix model `Mat2` for `PSL(2, 19)` with exact group axioms:
   closure, associativity (`pmul_assoc`), identity (`pmul_one_left`, `pmul_one_right`),
   and inverses (`pmul_inv_left`, `pmul_inv_right`).
2. Exact cardinality `card_PSL2_19 : allCanonSL2.length = 3420`, together with
   `nodup_allCanonSL2 : allCanonSL2.Nodup` and completeness
   `mem_allCanonSL2_iff : m ∈ allCanonSL2 ↔ isCanonSL2 m = true`.
3. Complete Cayley–Hamilton trace/order classification of all elements of `PSL(2, 19)`
   (`tr = 0` yields involutions; `tr ∈ {6, 8, 11, 13}` yields elements of order `10`
   whose 5th power is an involution; every other trace yields odd order dividing `3, 5, 9,` or `19`).
4. Explicit certificate of all `171` involutions, `171` commuting involution triples
   `(i, j, k)` with `t_i · t_j = t_j · t_i = t_k`, and the `171 × 171` `𝔽₂`-inverse matrix `C`
   verified in the kernel to satisfy `C · B = I₁₇₁ (mod 2)`.
5. Main theorem (`no_nontrivial_two_torsion_semichar` and its `{±1}`-valued corollary
   `no_nontrivial_pm1_semichar`):
   every 2-torsion semicharacter on `PSL(2, 19)` is identically trivial (`f g = false`,
   equivalently `f g = 1`, for all `g ∈ PSL(2, 19)`).

**Scope note on connecting to `|Ĝ|`:**
By Cauchy's theorem for finite abelian groups, a finite abelian group `Ĝ` has even order
if and only if it contains an element of order `2`. Since the only semicharacter
`f : PSL(2, 19) → {±1}` is the trivial one, `2 ∤ |Ĝ|`, and therefore
`3420 = |PSL(2, 19)| ∤ |Ĝ|`.
-/

namespace AlonPSL2_19

/-! ## 1. Arithmetic in `ℤ/19ℤ` -/

/-- Additive inverse modulo `19`, returning a value in `0..18`. -/
def neg19 (x : Nat) : Nat := (19 - x % 19) % 19

/-- Multiplicative inverse modulo `19` (`inv19 0 = 0`). -/
def inv19 : Nat → Nat
  | 1 => 1  | 2 => 10 | 3 => 13 | 4 => 5  | 5 => 4  | 6 => 16
  | 7 => 11 | 8 => 12 | 9 => 17 | 10 => 2 | 11 => 7 | 12 => 8
  | 13 => 3 | 14 => 15 | 15 => 14 | 16 => 6 | 17 => 9 | 18 => 18
  | _ => 0

theorem neg19_lt (x : Nat) : neg19 x < 19 := by
  unfold neg19; exact Nat.mod_lt _ (by omega)

theorem neg19_mod (x : Nat) : neg19 (x % 19) = neg19 x := by
  unfold neg19; simp

theorem neg19_neg19 (x : Nat) : neg19 (neg19 x) = x % 19 := by
  unfold neg19
  have h : x % 19 < 19 := Nat.mod_lt x (by omega)
  omega

theorem neg19_add_eq (x : Nat) : (x + neg19 x) % 19 = 0 := by
  unfold neg19
  have h : x % 19 < 19 := Nat.mod_lt x (by omega)
  omega

theorem eq_neg19_of_add_zero (a b : Nat) (h : (a + b) % 19 = 0) : a % 19 = neg19 b := by
  unfold neg19
  have ha : a % 19 < 19 := Nat.mod_lt a (by omega)
  have hb : b % 19 < 19 := Nat.mod_lt b (by omega)
  omega

theorem neg19_mul_left (x y : Nat) : (neg19 x * y) % 19 = neg19 (x * y) := by
  apply eq_neg19_of_add_zero
  rw [← Nat.add_mul, Nat.add_comm, Nat.mul_mod, neg19_add_eq, Nat.zero_mul]

theorem neg19_mul_right (x y : Nat) : (x * neg19 y) % 19 = neg19 (x * y) := by
  rw [Nat.mul_comm x (neg19 y), neg19_mul_left, Nat.mul_comm]

theorem neg19_add (x y : Nat) : neg19 (x + y) = (neg19 x + neg19 y) % 19 := by
  unfold neg19
  have hx : x % 19 < 19 := Nat.mod_lt x (by omega)
  have hy : y % 19 < 19 := Nat.mod_lt y (by omega)
  omega

theorem mul_inv19 (x : Nat) (h1 : 0 < x) (h2 : x < 19) : (x * inv19 x) % 19 = 1 := by
  match x with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
  | 0 => omega
  | _ + 19 => omega

theorem inv19_lt (x : Nat) : inv19 x < 19 := by
  match x with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | 0 => decide
  | n + 19 =>
    have : inv19 (n + 19) = 0 := rfl
    omega

theorem mod19_cancel_left (a b c : Nat) (h1 : 0 < a) (h2 : a < 19) (hc : c < 19)
    (heq : (a * b) % 19 = (a * c) % 19) : b % 19 = c := by
  have hi := mul_inv19 a h1 h2
  have hb : ((inv19 a * (a * b)) % 19) = b % 19 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (inv19 a) a, Nat.mul_mod, hi]; simp
  have hcr : ((inv19 a * (a * c)) % 19) = c % 19 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (inv19 a) a, Nat.mul_mod, hi]; simp
  have hmid : (inv19 a * (a * b)) % 19 = (inv19 a * (a * c)) % 19 := by
    rw [Nat.mul_mod (inv19 a) (a * b), heq, ← Nat.mul_mod (inv19 a) (a * c)]
  rw [← hb, hmid, hcr, Nat.mod_eq_of_lt hc]

theorem a_sq_add_one_ne_zero (a : Nat) (ha : a < 19) : (a * a + 1) % 19 ≠ 0 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | _ + 19 => omega

private theorem add_mod_left (a b : Nat) : (a % 19 + b) % 19 = (a + b) % 19 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_right (a b : Nat) : (a + b % 19) % 19 = (a + b) % 19 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mul_mod_left (a b : Nat) : (a % 19 * b) % 19 = (a * b) % 19 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_right (a b : Nat) : (a * (b % 19)) % 19 = (a * b) % 19 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem neg19_mul_neg19 (x y : Nat) : (neg19 x * neg19 y) % 19 = (x * y) % 19 := by
  rw [neg19_mul_left, ← neg19_mod (x * neg19 y), neg19_mul_right, neg19_neg19]

private theorem mod_add_cong (a a' b b' : Nat) (ha : a % 19 = a' % 19) (hb : b % 19 = b' % 19) :
    (a + b) % 19 = (a' + b') % 19 := by
  rw [Nat.add_mod a b, Nat.add_mod a' b', ha, hb]

private theorem mod_mul_cong (a a' b b' : Nat) (ha : a % 19 = a' % 19) (hb : b % 19 = b' % 19) :
    (a * b) % 19 = (a' * b') % 19 := by
  rw [Nat.mul_mod a b, Nat.mul_mod a' b', ha, hb]

private theorem mul_add_eq_mod (a b c d : Nat) :
    (a % 19 * b + c % 19 * d) % 19 = (a * b + c * d) % 19 :=
  mod_add_cong _ _ _ _ (mul_mod_left a b) (mul_mod_left c d)

/-! ## 2. Matrices over `ℤ/19ℤ` and the group `PSL(2, 19)` -/

/-- A `2 × 2` matrix `[[a, b], [c, d]]` with entries viewed modulo `19`. -/
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

/-- Identity matrix `I`. -/
def oneM : Mat2 := ⟨1, 0, 0, 1⟩

/-- Negation `-m` modulo `19`. -/
def negM (m : Mat2) : Mat2 := ⟨neg19 m.a, neg19 m.b, neg19 m.c, neg19 m.d⟩

/-- Matrix multiplication modulo `19`. -/
def mulM (x y : Mat2) : Mat2 :=
  ⟨(x.a * y.a + x.b * y.c) % 19,
   (x.a * y.b + x.b * y.d) % 19,
   (x.c * y.a + x.d * y.c) % 19,
   (x.c * y.b + x.d * y.d) % 19⟩

/-- Adjugate matrix `[[d, -b], [-c, a]]` (equals inverse in `SL(2, 19)`). -/
def adjM (m : Mat2) : Mat2 := ⟨m.d % 19, neg19 m.b, neg19 m.c, m.a % 19⟩

/-- Trace modulo `19`. -/
def tr19 (m : Mat2) : Nat := (m.a + m.d) % 19

/-- Linear combination `u • g + v • I` modulo `19`. -/
def linComb (u v : Nat) (g : Mat2) : Mat2 :=
  ⟨(u * g.a + v) % 19, (u * g.b) % 19, (u * g.c) % 19, (u * g.d + v) % 19⟩

/-- All entries strictly below `19`. -/
def isValid (m : Mat2) : Bool :=
  (m.a < 19) && (m.b < 19) && (m.c < 19) && (m.d < 19)

/-- Determinant `1` modulo `19` (`ad ≡ bc + 1 (mod 19)`). -/
def isSL2 (m : Mat2) : Bool :=
  isValid m && ((m.a * m.d) % 19 == (m.b * m.c + 1) % 19)

/-- Canonical sign choice for `SL(2, 19) / {±I}`:
    picks the unique representative in `{m, -m}` with
    `0 < a < 10` or `(a = 0 ∧ 0 < b < 10)`. -/
def isPosSign (m : Mat2) : Bool :=
  (0 < m.a && m.a < 10) || (m.a == 0 && 0 < m.b && m.b < 10)

/-- Canonical representative of `m` in `PSL(2, 19)`. -/
def canon (m : Mat2) : Mat2 :=
  if isPosSign m then m else negM m

/-- Canonical membership predicate for `PSL(2, 19)`. -/
def isCanonSL2 (m : Mat2) : Bool :=
  isSL2 m && isPosSign m

/-- Group multiplication in `PSL(2, 19)`. -/
def pmul (x y : Mat2) : Mat2 := canon (mulM x y)

/-- Group inverse in `PSL(2, 19)`. -/
def pinv (x : Mat2) : Mat2 := canon (adjM x)

/-- Ordinary matrix power modulo `19`. -/
def powM (g : Mat2) : Nat → Mat2
  | 0 => oneM
  | k + 1 => mulM (powM g k) g

/-- Power in `PSL(2, 19)`. -/
def ppow (g : Mat2) : Nat → Mat2
  | 0 => oneM
  | k + 1 => pmul (ppow g k) g

private theorem mat_ext {x y : Mat2} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

theorem isValid_oneM : isValid oneM = true := by decide
theorem isSL2_oneM : isSL2 oneM = true := by decide
theorem isPosSign_oneM : isPosSign oneM = true := by decide
theorem isCanonSL2_oneM : isCanonSL2 oneM = true := by decide

theorem isValid_negM (m : Mat2) : isValid (negM m) = true := by
  simp [isValid, negM, neg19_lt]

theorem isValid_mulM (x y : Mat2) : isValid (mulM x y) = true := by
  simp [isValid, mulM, Nat.mod_lt _ (by omega : 0 < 19)]

theorem isValid_adjM (m : Mat2) : isValid (adjM m) = true := by
  simp [isValid, adjM, neg19_lt, Nat.mod_lt _ (by omega : 0 < 19)]

theorem isValid_of_isSL2 {m : Mat2} (h : isSL2 m = true) : isValid m = true := by
  simp [isSL2] at h; exact h.1

theorem det_of_isSL2 {m : Mat2} (h : isSL2 m = true) :
    (m.a * m.d) % 19 = (m.b * m.c + 1) % 19 := by
  simp [isSL2] at h; exact h.2

theorem isSL2_of_isCanonSL2 {m : Mat2} (h : isCanonSL2 m = true) : isSL2 m = true := by
  simp [isCanonSL2] at h; exact h.1

theorem isPosSign_of_isCanonSL2 {m : Mat2} (h : isCanonSL2 m = true) : isPosSign m = true := by
  simp [isCanonSL2] at h; exact h.2

theorem isValid_bounds {m : Mat2} (h : isValid m = true) :
    m.a < 19 ∧ m.b < 19 ∧ m.c < 19 ∧ m.d < 19 := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem negM_negM {m : Mat2} (h : isValid m = true) : negM (negM m) = m := by
  obtain ⟨ha, hb, hc, hd⟩ := isValid_bounds h
  apply mat_ext <;> simp [negM, neg19_neg19, Nat.mod_eq_of_lt, ha, hb, hc, hd]

theorem isSL2_negM {m : Mat2} (h : isSL2 m = true) : isSL2 (negM m) = true := by
  have hd := det_of_isSL2 h
  rw [isSL2, isValid_negM, Bool.true_and, beq_iff_eq]
  change (neg19 m.a * neg19 m.d) % 19 = (neg19 m.b * neg19 m.c + 1) % 19
  rw [neg19_mul_neg19, ← add_mod_left, neg19_mul_neg19, add_mod_left, hd]

theorem isSL2_mulM {x y : Mat2} (hx : isSL2 x = true) (hy : isSL2 y = true) :
    isSL2 (mulM x y) = true := by
  have hdx := det_of_isSL2 hx
  have hdy := det_of_isSL2 hy
  rw [isSL2, isValid_mulM, Bool.true_and, beq_iff_eq]
  change (((x.a * y.a + x.b * y.c) % 19) * ((x.c * y.b + x.d * y.d) % 19)) % 19 =
         (((x.a * y.b + x.b * y.d) % 19) * ((x.c * y.a + x.d * y.c) % 19) + 1) % 19
  rw [mul_mod_left, mul_mod_right, ← add_mod_left, mul_mod_left, mul_mod_right, add_mod_left]
  let S := x.a * y.a * x.c * y.b + x.b * y.c * x.d * y.d
  have hL : (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) =
      S + (x.a * x.d) * (y.a * y.d) + (x.b * x.c) * (y.b * y.c) := by
    dsimp [S]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
               Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hR : (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c) + 1 =
      S + ((x.a * x.d) * (y.b * y.c) + (x.b * x.c) * (y.a * y.d) + 1) := by
    dsimp [S]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
               Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hL, hR]
  have eq1 : ((x.a * x.d) * (y.a * y.d)) % 19 =
      ((x.b * x.c) * (y.b * y.c) + x.b * x.c + y.b * y.c + 1) % 19 := by
    rw [mod_mul_cong _ _ _ _ hdx hdy]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
               Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have eq2 : ((x.a * x.d) * (y.b * y.c) + (x.b * x.c) * (y.a * y.d) + 1) % 19 =
      ((x.b * x.c) * (y.b * y.c) + (x.b * x.c) * (y.b * y.c) + x.b * x.c + y.b * y.c + 1) % 19 := by
    have c1 : ((x.a * x.d) * (y.b * y.c)) % 19 = ((x.b * x.c + 1) * (y.b * y.c)) % 19 :=
      mod_mul_cong _ _ _ _ hdx rfl
    have c2 : ((x.b * x.c) * (y.a * y.d)) % 19 = ((x.b * x.c) * (y.b * y.c + 1)) % 19 :=
      mod_mul_cong _ _ _ _ rfl hdy
    rw [mod_add_cong _ _ 1 1 (mod_add_cong _ _ _ _ c1 c2) rfl]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
               Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h1 : (S + (x.a * x.d) * (y.a * y.d) + (x.b * x.c) * (y.b * y.c)) % 19 =
      (S + ((x.b * x.c) * (y.b * y.c) + x.b * x.c + y.b * y.c + 1) + (x.b * x.c) * (y.b * y.c)) % 19 :=
    mod_add_cong _ _ _ _ (mod_add_cong S S _ _ rfl eq1) rfl
  have h2 : (S + ((x.a * x.d) * (y.b * y.c) + (x.b * x.c) * (y.a * y.d) + 1)) % 19 =
      (S + ((x.b * x.c) * (y.b * y.c) + (x.b * x.c) * (y.b * y.c) + x.b * x.c + y.b * y.c + 1)) % 19 :=
    mod_add_cong S S _ _ rfl eq2
  rw [h1, h2]
  congr 1
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem isSL2_adjM {m : Mat2} (h : isSL2 m = true) : isSL2 (adjM m) = true := by
  have hd := det_of_isSL2 h
  rw [isSL2, isValid_adjM, Bool.true_and, beq_iff_eq]
  change (m.d % 19 * (m.a % 19)) % 19 = (neg19 m.b * neg19 m.c + 1) % 19
  rw [mul_mod_left, mul_mod_right, Nat.mul_comm m.d m.a,
      ← add_mod_left, neg19_mul_neg19, add_mod_left, hd]

theorem isPosSign_xor {m : Mat2} (h : isSL2 m = true) :
    isPosSign (negM m) = !isPosSign m := by
  have ⟨ha, hb, _, _⟩ := isValid_bounds (isValid_of_isSL2 h)
  have hd := det_of_isSL2 h
  have hnz : ¬ (m.a = 0 ∧ m.b = 0) := by
    intro ⟨ea, eb⟩; simp [ea, eb] at hd
  have hna : neg19 m.a = if m.a = 0 then 0 else 19 - m.a := by
    unfold neg19; split <;> omega
  have hnb : neg19 m.b = if m.b = 0 then 0 else 19 - m.b := by
    unfold neg19; split <;> omega
  simp only [isPosSign, negM, hna, hnb]
  · by_cases ha0 : m.a = 0
    · have hb0 : m.b ≠ 0 := fun eb => hnz ⟨ha0, eb⟩
      by_cases hb10 : m.b < 10
      · simp only [ha0, hb0, hb10, ite_true, ite_false, Nat.lt_irrefl,
                   beq_self_eq_true, Bool.true_and]
        have hL : decide (19 - m.b < 10) = false := decide_eq_false (by omega)
        have hR : decide (0 < m.b) = true := decide_eq_true (by omega)
        simp [hL, hR]
      · simp only [ha0, hb0, hb10, ite_true, ite_false, Nat.lt_irrefl,
                   beq_self_eq_true, Bool.true_and]
        have h1 : decide (0 < 19 - m.b) = true := decide_eq_true (by omega)
        have h2 : decide (19 - m.b < 10) = true := decide_eq_true (by omega)
        simp [h1, h2]
    · by_cases ha10 : m.a < 10
      · simp only [ha0, ha10, ite_false]
        have h1 : decide (19 - m.a < 10) = false := decide_eq_false (by omega)
        have h2 : (19 - m.a == 0) = false := by simp; omega
        have h3 : decide (0 < m.a) = true := decide_eq_true (by omega)
        simp [h1, h2, h3]
      · simp only [ha0, ha10, ite_false]
        have h1 : decide (0 < 19 - m.a) = true := decide_eq_true (by omega)
        have h2 : decide (19 - m.a < 10) = true := decide_eq_true (by omega)
        have h3 : (m.a == 0) = false := by simp; omega
        simp [h1, h2, h3]

theorem canon_negM {m : Mat2} (h : isSL2 m = true) : canon (negM m) = canon m := by
  have hv := isValid_of_isSL2 h
  unfold canon
  rw [isPosSign_xor h, negM_negM hv]
  cases isPosSign m <;> rfl

theorem canon_eq_self {m : Mat2} (h : isPosSign m = true) : canon m = m := by
  simp [canon, h]

theorem isCanonSL2_canon {m : Mat2} (h : isSL2 m = true) : isCanonSL2 (canon m) = true := by
  unfold canon
  cases hp : isPosSign m
  · simp only [Bool.false_eq_true, ite_false, isCanonSL2, isSL2_negM h, Bool.true_and]
    rw [isPosSign_xor h, hp]; rfl
  · simp [isCanonSL2, h, hp]

theorem isCanonSL2_pmul {x y : Mat2} (hx : isCanonSL2 x = true) (hy : isCanonSL2 y = true) :
    isCanonSL2 (pmul x y) = true :=
  isCanonSL2_canon (isSL2_mulM (isSL2_of_isCanonSL2 hx) (isSL2_of_isCanonSL2 hy))

theorem isCanonSL2_ppow {g : Mat2} (hg : isCanonSL2 g = true) :
    ∀ k : Nat, isCanonSL2 (ppow g k) = true
  | 0 => isCanonSL2_oneM
  | k + 1 => isCanonSL2_pmul (isCanonSL2_ppow hg k) hg

theorem mulM_oneM_left {m : Mat2} (h : isValid m = true) : mulM oneM m = m := by
  obtain ⟨ha, hb, hc, hd⟩ := isValid_bounds h
  apply mat_ext <;> simp [mulM, oneM, Nat.mod_eq_of_lt, ha, hb, hc, hd]

theorem mulM_oneM_right {m : Mat2} (h : isValid m = true) : mulM m oneM = m := by
  obtain ⟨ha, hb, hc, hd⟩ := isValid_bounds h
  apply mat_ext <;> simp [mulM, oneM, Nat.mod_eq_of_lt, ha, hb, hc, hd]

private theorem neg19_pair_sum (p q : Nat) :
    (neg19 p + neg19 q) % 19 = neg19 (p + q) := (neg19_add p q).symm

private theorem neg19_mod_eq (x : Nat) : neg19 x % 19 = neg19 x :=
  Nat.mod_eq_of_lt (neg19_lt x)

private theorem mulM_neg_entry_left (a b c d : Nat) :
    (neg19 a * b + neg19 c * d) % 19 = neg19 ((a * b + c * d) % 19) := by
  rw [neg19_mod, ← neg19_pair_sum]
  exact mod_add_cong _ _ _ _ ((neg19_mul_left a b).trans (neg19_mod_eq _).symm)
                             ((neg19_mul_left c d).trans (neg19_mod_eq _).symm)

private theorem mulM_neg_entry_right (a b c d : Nat) :
    (a * neg19 b + c * neg19 d) % 19 = neg19 ((a * b + c * d) % 19) := by
  rw [neg19_mod, ← neg19_pair_sum]
  exact mod_add_cong _ _ _ _ ((neg19_mul_right a b).trans (neg19_mod_eq _).symm)
                             ((neg19_mul_right c d).trans (neg19_mod_eq _).symm)

theorem mulM_negM_left (x y : Mat2) : mulM (negM x) y = negM (mulM x y) := by
  apply mat_ext <;> exact mulM_neg_entry_left _ _ _ _

theorem mulM_negM_right (x y : Mat2) : mulM x (negM y) = negM (mulM x y) := by
  apply mat_ext <;> exact mulM_neg_entry_right _ _ _ _

private theorem mulM_entry_assoc (a b c d e f g h : Nat) :
    (((a * c + b * e) % 19) * g + ((a * d + b * f) % 19) * h) % 19 =
    (a * ((c * g + d * h) % 19) + b * ((e * g + f * h) % 19)) % 19 := by
  rw [mul_add_eq_mod,
      ← mod_add_cong (a * _) (a * _) (b * _) (b * _) (mul_mod_right a _).symm (mul_mod_right b _).symm]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm]

theorem mulM_assoc (x y z : Mat2) : mulM (mulM x y) z = mulM x (mulM y z) := by
  apply mat_ext <;> exact mulM_entry_assoc _ _ _ _ _ _ _ _

theorem mulM_adjM_right {m : Mat2} (h : isSL2 m = true) : mulM m (adjM m) = oneM := by
  have hd := det_of_isSL2 h
  apply mat_ext
  · change (m.a * (m.d % 19) + m.b * neg19 m.c) % 19 = 1
    rw [mod_add_cong _ (m.b * m.c + 1) _ (neg19 (m.b * m.c))
          ((mul_mod_right m.a m.d).trans hd) ((neg19_mul_right m.b m.c).trans (neg19_mod_eq _).symm)]
    have hm := neg19_add_eq (m.b * m.c); omega
  · change (m.a * neg19 m.b + m.b * (m.a % 19)) % 19 = 0
    rw [mod_add_cong _ (neg19 (m.a * m.b)) _ (m.a * m.b)
          ((neg19_mul_right m.a m.b).trans (neg19_mod_eq _).symm)
          ((mul_mod_right m.b m.a).trans (by rw [Nat.mul_comm])),
        Nat.add_comm, neg19_add_eq]
  · change (m.c * (m.d % 19) + m.d * neg19 m.c) % 19 = 0
    rw [mod_add_cong _ (m.c * m.d) _ (neg19 (m.c * m.d))
          (mul_mod_right m.c m.d)
          ((neg19_mul_right m.d m.c).trans (by rw [Nat.mul_comm, neg19_mod_eq])),
        neg19_add_eq]
  · change (m.c * neg19 m.b + m.d * (m.a % 19)) % 19 = 1
    rw [mod_add_cong _ (neg19 (m.b * m.c)) _ (m.b * m.c + 1)
          ((neg19_mul_right m.c m.b).trans (by rw [Nat.mul_comm, neg19_mod_eq]))
          ((mul_mod_right m.d m.a).trans (by rw [Nat.mul_comm]; exact hd))]
    have hm := neg19_add_eq (m.b * m.c); omega

theorem mulM_adjM_left {m : Mat2} (h : isSL2 m = true) : mulM (adjM m) m = oneM := by
  have hd := det_of_isSL2 h
  apply mat_ext
  · change ((m.d % 19) * m.a + neg19 m.b * m.c) % 19 = 1
    rw [mod_add_cong _ (m.b * m.c + 1) _ (neg19 (m.b * m.c))
          ((mul_mod_left m.d m.a).trans (by rw [Nat.mul_comm]; exact hd))
          ((neg19_mul_left m.b m.c).trans (neg19_mod_eq _).symm)]
    have hm := neg19_add_eq (m.b * m.c); omega
  · change ((m.d % 19) * m.b + neg19 m.b * m.d) % 19 = 0
    rw [mod_add_cong _ (m.d * m.b) _ (neg19 (m.d * m.b))
          (mul_mod_left m.d m.b)
          ((neg19_mul_left m.b m.d).trans (by rw [Nat.mul_comm, neg19_mod_eq])),
        neg19_add_eq]
  · change (neg19 m.c * m.a + (m.a % 19) * m.c) % 19 = 0
    rw [mod_add_cong _ (neg19 (m.a * m.c)) _ (m.a * m.c)
          ((neg19_mul_left m.c m.a).trans (by rw [Nat.mul_comm, neg19_mod_eq]))
          (mul_mod_left m.a m.c),
        Nat.add_comm, neg19_add_eq]
  · change (neg19 m.c * m.b + (m.a % 19) * m.d) % 19 = 1
    rw [mod_add_cong _ (neg19 (m.b * m.c)) _ (m.b * m.c + 1)
          ((neg19_mul_left m.c m.b).trans (by rw [Nat.mul_comm, neg19_mod_eq]))
          ((mul_mod_left m.a m.d).trans hd)]
    have hm := neg19_add_eq (m.b * m.c); omega

private theorem canon_mulM_canon_left {x y : Mat2} (hx : isSL2 x = true) (hy : isSL2 y = true) :
    canon (mulM (canon x) y) = canon (mulM x y) := by
  unfold canon
  cases isPosSign x
  · simp only [Bool.false_eq_true, ite_false]
    rw [mulM_negM_left]
    exact canon_negM (isSL2_mulM hx hy)
  · simp

private theorem canon_mulM_canon_right {x y : Mat2} (hx : isSL2 x = true) (hy : isSL2 y = true) :
    canon (mulM x (canon y)) = canon (mulM x y) := by
  unfold canon
  cases isPosSign y
  · simp only [Bool.false_eq_true, ite_false]
    rw [mulM_negM_right]
    exact canon_negM (isSL2_mulM hx hy)
  · simp

theorem pmul_one_left {m : Mat2} (h : isCanonSL2 m = true) : pmul oneM m = m := by
  unfold pmul
  rw [mulM_oneM_left (isValid_of_isSL2 (isSL2_of_isCanonSL2 h))]
  exact canon_eq_self (isPosSign_of_isCanonSL2 h)

theorem pmul_one_right {m : Mat2} (h : isCanonSL2 m = true) : pmul m oneM = m := by
  unfold pmul
  rw [mulM_oneM_right (isValid_of_isSL2 (isSL2_of_isCanonSL2 h))]
  exact canon_eq_self (isPosSign_of_isCanonSL2 h)

theorem pmul_assoc {x y z : Mat2} (hx : isCanonSL2 x = true) (hy : isCanonSL2 y = true)
    (hz : isCanonSL2 z = true) : pmul (pmul x y) z = pmul x (pmul y z) := by
  have sx := isSL2_of_isCanonSL2 hx
  have sy := isSL2_of_isCanonSL2 hy
  have sz := isSL2_of_isCanonSL2 hz
  unfold pmul
  rw [canon_mulM_canon_left (isSL2_mulM sx sy) sz,
      canon_mulM_canon_right sx (isSL2_mulM sy sz),
      mulM_assoc]

theorem pmul_inv_right {m : Mat2} (h : isCanonSL2 m = true) : pmul m (pinv m) = oneM := by
  have sm := isSL2_of_isCanonSL2 h
  unfold pmul pinv
  rw [canon_mulM_canon_right sm (isSL2_adjM sm), mulM_adjM_right sm]
  exact canon_eq_self isPosSign_oneM

theorem pmul_inv_left {m : Mat2} (h : isCanonSL2 m = true) : pmul (pinv m) m = oneM := by
  have sm := isSL2_of_isCanonSL2 h
  unfold pmul pinv
  rw [canon_mulM_canon_left (isSL2_adjM sm) sm, mulM_adjM_left sm]
  exact canon_eq_self isPosSign_oneM

theorem isSL2_powM {g : Mat2} (hg : isSL2 g = true) : ∀ k : Nat, isSL2 (powM g k) = true
  | 0 => isSL2_oneM
  | k + 1 => isSL2_mulM (isSL2_powM hg k) hg

theorem ppow_eq_canon_powM {g : Mat2} (hg : isCanonSL2 g = true) :
    ∀ k : Nat, ppow g k = canon (powM g k)
  | 0 => by simp [ppow, powM, canon, isPosSign_oneM]
  | k + 1 => by
      have sg := isSL2_of_isCanonSL2 hg
      simp only [ppow, powM, pmul]
      rw [ppow_eq_canon_powM hg k]
      exact canon_mulM_canon_left (isSL2_powM sg k) sg

theorem ppow_add {g : Mat2} (hg : isCanonSL2 g = true) (m : Nat) :
    ∀ n : Nat, ppow g (m + n) = pmul (ppow g m) (ppow g n)
  | 0 => by simp [ppow, pmul_one_right (isCanonSL2_ppow hg m)]
  | n + 1 => by
      rw [← Nat.add_assoc, ppow, ppow_add hg m n, ppow,
          pmul_assoc (isCanonSL2_ppow hg m) (isCanonSL2_ppow hg n) hg]

theorem ppow_mul {g : Mat2} (hg : isCanonSL2 g = true) (m : Nat) :
    ∀ n : Nat, ppow (ppow g m) n = ppow g (m * n)
  | 0 => by simp [ppow]
  | n + 1 => by
      rw [ppow, ppow_mul hg m n, Nat.mul_succ, ppow_add hg (m * n) m]

theorem ppow_comm {g : Mat2} (hg : isCanonSL2 g = true) (m n : Nat) :
    pmul (ppow g m) (ppow g n) = pmul (ppow g n) (ppow g m) := by
  rw [← ppow_add hg m n, ← ppow_add hg n m, Nat.add_comm]

/-! ## 3. Cayley–Hamilton identity and trace classification of `PSL(2, 19)` -/

/-- Coefficients `(u, v)` of `X^k ≡ u·X + v (mod X² - t·X + 1)` over `ℤ/19ℤ`. -/
def polyPow (t : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      let (u, v) := polyPow t k
      ((u * t + v) % 19, neg19 u)

private theorem ch_diag (a d b c : Nat) (heq : (a * d) % 19 = (b * c + 1) % 19) :
    (a * a + b * c) % 19 = ((a + d) * a + 18) % 19 := by
  have hsum : (a * a + b * c + 1) % 19 = ((a + d) * a) % 19 := by
    rw [Nat.add_assoc, mod_add_cong (a * a) (a * a) (b * c + 1) (a * d) rfl heq.symm]
    congr 1; simp [Nat.mul_add, Nat.mul_comm]
  omega

private theorem ch_diag_lin (u v a d b c : Nat) (heq : (a * d) % 19 = (b * c + 1) % 19) :
    (((u * a + v) % 19) * a + ((u * b) % 19) * c) % 19 =
    (((u * ((a + d) % 19) + v) % 19) * a + neg19 u) % 19 := by
  have hL : (((u * a + v) % 19) * a + ((u * b) % 19) * c) % 19 =
      (u * (a * a + b * c) + v * a) % 19 := by
    rw [mul_add_eq_mod]; congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
  have hn : neg19 u % 19 = (u * 18) % 19 := by
    rw [Nat.mod_eq_of_lt (neg19_lt u)]
    have h := neg19_mul_right u 1
    rw [Nat.mul_one] at h
    exact h.symm
  have hR : (((u * ((a + d) % 19) + v) % 19) * a + neg19 u) % 19 =
      (u * ((a + d) * a + 18) + v * a) % 19 := by
    have h1 : (u * ((a + d) % 19) + v) % 19 = (u * (a + d) + v) % 19 :=
      mod_add_cong _ _ v v (mul_mod_right u (a + d)) rfl
    rw [mod_add_cong _ _ _ _ ((mul_mod_left _ a).trans (mod_mul_cong _ _ a a h1 rfl)) hn]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
  rw [hL, hR]
  exact mod_add_cong _ _ _ _ (mod_mul_cong u u _ _ rfl (ch_diag a d b c heq)) rfl

private theorem ch_offdiag_lin (u v a d x : Nat) :
    (((u * a + v) % 19) * x + ((u * x) % 19) * d) % 19 =
    (((u * ((a + d) % 19) + v) % 19) * x) % 19 := by
  have h1 : (u * ((a + d) % 19) + v) % 19 = (u * (a + d) + v) % 19 :=
    mod_add_cong _ _ v v (mul_mod_right u (a + d)) rfl
  rw [mul_add_eq_mod, mul_mod_left, mod_mul_cong _ _ x x h1 rfl]
  congr 1
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm]

private theorem linComb_step {g : Mat2} (hg : isSL2 g = true) (u v : Nat) :
    mulM (linComb u v g) g = linComb ((u * tr19 g + v) % 19) (neg19 u) g := by
  have hd := det_of_isSL2 hg
  apply mat_ext
  · exact ch_diag_lin u v g.a g.d g.b g.c hd
  · exact ch_offdiag_lin u v g.a g.d g.b
  · have h := ch_offdiag_lin u v g.d g.a g.c
    simpa [mulM, linComb, tr19, Nat.add_comm] using h
  · have hd' : (g.d * g.a) % 19 = (g.c * g.b + 1) % 19 := by
      rw [Nat.mul_comm g.d g.a, Nat.mul_comm g.c g.b]; exact hd
    have h := ch_diag_lin u v g.d g.a g.c g.b hd'
    simpa [mulM, linComb, tr19, Nat.add_comm] using h

theorem powM_eq_linComb {g : Mat2} (hg : isSL2 g = true) :
    ∀ k : Nat, powM g k = linComb (polyPow (tr19 g) k).1 (polyPow (tr19 g) k).2 g
  | 0 => by apply mat_ext <;> simp [powM, polyPow, linComb, oneM]
  | k + 1 => by rw [powM, powM_eq_linComb hg k, linComb_step hg, polyPow]

theorem ppow_eq_one_of_polyPow {g : Mat2} (hg : isCanonSL2 g = true) {k : Nat}
    (h : polyPow (tr19 g) k = (0, 1) ∨ polyPow (tr19 g) k = (0, 18)) :
    ppow g k = oneM := by
  have sg := isSL2_of_isCanonSL2 hg
  rw [ppow_eq_canon_powM hg k, powM_eq_linComb sg k]
  rcases h with h1 | h18
  · rw [h1]
    have : linComb 0 1 g = oneM := by apply mat_ext <;> simp [linComb, oneM]
    rw [this]; exact canon_eq_self isPosSign_oneM
  · rw [h18]
    have : linComb 0 18 g = negM oneM := by apply mat_ext <;> simp [linComb, negM, oneM, neg19]
    rw [this, canon_negM isSL2_oneM]; exact canon_eq_self isPosSign_oneM

theorem tr19_canon {m : Mat2} (h : tr19 m = 0) : tr19 (canon m) = 0 := by
  unfold canon
  split
  · exact h
  · change (neg19 m.a + neg19 m.d) % 19 = 0
    rw [← neg19_add, ← neg19_mod, show (m.a + m.d) % 19 = 0 from h]
    rfl

theorem tr19_ppow {g : Mat2} (hg : isCanonSL2 g = true) (k : Nat) :
    let p := polyPow (tr19 g) k
    (p.1 * tr19 g + 2 * p.2) % 19 = 0 → tr19 (ppow g k) = 0 := by
  intro p hp
  have sg := isSL2_of_isCanonSL2 hg
  rw [ppow_eq_canon_powM hg k, powM_eq_linComb sg k]
  apply tr19_canon
  change ((p.1 * g.a + p.2) % 19 + (p.1 * g.d + p.2) % 19) % 19 = 0
  rw [add_mod_left, add_mod_right]
  have hcalc : (p.1 * g.a + p.2 + (p.1 * g.d + p.2)) % 19 =
      (p.1 * ((g.a + g.d) % 19) + 2 * p.2) % 19 := by
    have h1 : (p.1 * (g.a + g.d) + 2 * p.2) % 19 =
        (p.1 * ((g.a + g.d) % 19) + 2 * p.2) % 19 :=
      mod_add_cong _ _ (2 * p.2) (2 * p.2) (mul_mod_right p.1 (g.a + g.d)).symm rfl
    rw [← h1]
    congr 1; simp only [Nat.mul_add, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hcalc]
  exact hp

/-- Exact trace-order classification for all 19 traces in `ℤ/19ℤ`. -/
theorem trace_classification (t : Nat) (ht : t < 19) :
    (t = 0) ∨
    (polyPow t 3 = (0, 1) ∨ polyPow t 3 = (0, 18)) ∨
    (polyPow t 5 = (0, 1) ∨ polyPow t 5 = (0, 18)) ∨
    (polyPow t 9 = (0, 1) ∨ polyPow t 9 = (0, 18)) ∨
    (polyPow t 19 = (0, 1) ∨ polyPow t 19 = (0, 18)) ∨
    ((polyPow t 10 = (0, 1) ∨ polyPow t 10 = (0, 18)) ∧
     ((polyPow t 5).1 * t + 2 * (polyPow t 5).2) % 19 = 0) := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | _ + 19 => omega

/-! ## 4. Exact cardinality `|PSL(2, 19)| = 3420` -/

/-- Parametric enumeration of all canonical elements of `PSL(2, 19)`:
    - Case A (`a = 0, 1 ≤ b ≤ 9, d ∈ 0..18`): `9 × 19 = 171` elements
    - Case B (`1 ≤ a ≤ 9, b = 0, c ∈ 0..18`): `9 × 19 = 171` elements
    - Case C (`1 ≤ a ≤ 9, 1 ≤ b ≤ 18, d ∈ 0..18`): `9 × 18 × 19 = 3078` elements
    Total: `171 + 171 + 3078 = 3420`. -/
def caseA : List Mat2 :=
  (List.range 9).flatMap fun b0 =>
    let b := b0 + 1
    let c := neg19 (inv19 b)
    (List.range 19).map fun d => ⟨0, b, c, d⟩

def caseB : List Mat2 :=
  (List.range 9).flatMap fun a0 =>
    let a := a0 + 1
    let d := inv19 a
    (List.range 19).map fun c => ⟨a, 0, c, d⟩

def caseC : List Mat2 :=
  (List.range 9).flatMap fun a0 =>
    let a := a0 + 1
    (List.range 18).flatMap fun b0 =>
      let b := b0 + 1
      let ib := inv19 b
      (List.range 19).map fun d => ⟨a, b, ((a * d + 18) * ib) % 19, d⟩

def allCanonSL2 : List Mat2 := caseA ++ caseB ++ caseC

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.length_append, h a, ih, Nat.succ_mul, Nat.add_comm]

theorem card_PSL2_19 : allCanonSL2.length = 3420 := by
  simp only [allCanonSL2, List.length_append]
  have hA : caseA.length = 171 := by
    unfold caseA
    rw [length_flatMap_const _ _ 19 (fun _ => by simp)]
    simp
  have hB : caseB.length = 171 := by
    unfold caseB
    rw [length_flatMap_const _ _ 19 (fun _ => by simp)]
    simp
  have hC : caseC.length = 3078 := by
    unfold caseC
    rw [length_flatMap_const _ _ (18 * 19) (fun _ => by
      rw [length_flatMap_const _ _ 19 (fun _ => by simp)]
      simp)]
    simp
  omega

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      have ⟨hat, ht⟩ := List.nodup_cons.mp hl
      refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
      · exact ih ht (fun b hb => hf b (List.mem_cons_of_mem a hb))
          (fun b hb c hc hne x hxb hxc =>
            hd b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hne x hxb hxc)
      · intro x hx y hy hxy
        subst hxy
        simp only [List.mem_flatMap] at hy
        obtain ⟨b, hb, hxb⟩ := hy
        have hne : a ≠ b := fun heq => hat (heq ▸ hb)
        exact hd a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hx hxb

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hl ⊢
    refine ⟨?_, ih hl.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hab⟩ := hmem
    exact hl.1 ((hinj b a hab) ▸ hb)

theorem nodup_allCanonSL2 : allCanonSL2.Nodup := by
  have hA : caseA.Nodup := by
    apply nodup_flatMap List.nodup_range
    · intro b0 _
      exact nodup_map_inj (fun _ _ h => congrArg Mat2.d h) List.nodup_range
    · intro b1 _ b2 _ hne x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨_, _, h1⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
      have : b1 + 1 = b2 + 1 := congrArg Mat2.b (h1.trans h2.symm)
      exact hne (by omega)
  have hB : caseB.Nodup := by
    apply nodup_flatMap List.nodup_range
    · intro a0 _
      exact nodup_map_inj (fun _ _ h => congrArg Mat2.c h) List.nodup_range
    · intro a1 _ a2 _ hne x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨_, _, h1⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
      have : a1 + 1 = a2 + 1 := congrArg Mat2.a (h1.trans h2.symm)
      exact hne (by omega)
  have hC : caseC.Nodup := by
    apply nodup_flatMap List.nodup_range
    · intro a0 _
      apply nodup_flatMap List.nodup_range
      · intro b0 _
        exact nodup_map_inj (fun _ _ h => congrArg Mat2.d h) List.nodup_range
      · intro b1 _ b2 _ hne x hx1 hx2
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨_, _, h1⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        have : b1 + 1 = b2 + 1 := congrArg Mat2.b (h1.trans h2.symm)
        exact hne (by omega)
    · intro a1 _ a2 _ hne x hx1 hx2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨_, _, _, _, h1⟩ := hx1; obtain ⟨_, _, _, _, h2⟩ := hx2
      have : a1 + 1 = a2 + 1 := congrArg Mat2.a (h1.trans h2.symm)
      exact hne (by omega)
  have hAB : ∀ x, x ∈ caseA → x ∉ caseB := by
    intro x hxA hxB
    simp only [caseA, caseB, List.mem_flatMap, List.mem_map, List.mem_range] at hxA hxB
    obtain ⟨_, _, _, _, h1⟩ := hxA
    obtain ⟨a0, _, _, _, h2⟩ := hxB
    have : 0 = a0 + 1 := congrArg Mat2.a (h1.trans h2.symm)
    omega
  have hAC : ∀ x, x ∈ caseA → x ∉ caseC := by
    intro x hxA hxC
    simp only [caseA, caseC, List.mem_flatMap, List.mem_map, List.mem_range] at hxA hxC
    obtain ⟨_, _, _, _, h1⟩ := hxA
    obtain ⟨a0, _, _, _, _, _, h2⟩ := hxC
    have : 0 = a0 + 1 := congrArg Mat2.a (h1.trans h2.symm)
    omega
  have hBC : ∀ x, x ∈ caseB → x ∉ caseC := by
    intro x hxB hxC
    simp only [caseB, caseC, List.mem_flatMap, List.mem_map, List.mem_range] at hxB hxC
    obtain ⟨_, _, _, _, h1⟩ := hxB
    obtain ⟨_, _, b0, _, _, _, h2⟩ := hxC
    have : 0 = b0 + 1 := congrArg Mat2.b (h1.trans h2.symm)
    omega
  simp only [allCanonSL2, List.nodup_append]
  refine ⟨⟨hA, hB, fun x hx y hy heq => hAB x hx (heq ▸ hy)⟩, hC, ?_⟩
  intro x hx y hy heq
  subst heq
  rcases List.mem_append.mp hx with h1 | h2
  · exact hAC x h1 hy
  · exact hBC x h2 hy

private theorem cancel_inv19_right (b x : Nat) (hb0 : 0 < b) (hb19 : b < 19) :
    (b * ((x * inv19 b) % 19)) % 19 = x % 19 := by
  rw [mul_mod_right, Nat.mul_comm b (x * inv19 b), Nat.mul_assoc,
      ← mul_mod_right x (inv19 b * b), Nat.mul_comm (inv19 b) b,
      mul_inv19 b hb0 hb19, Nat.mul_one]

theorem mem_allCanonSL2_iff (m : Mat2) : m ∈ allCanonSL2 ↔ isCanonSL2 m = true := by
  constructor
  · intro hm
    simp only [allCanonSL2, List.mem_append] at hm
    rcases hm with (hA | hB) | hC
    · simp only [caseA, List.mem_flatMap, List.mem_map, List.mem_range] at hA
      obtain ⟨b0, hb0, d, hd, rfl⟩ := hA
      have hi := mul_inv19 (b0 + 1) (by omega) (by omega)
      have hc_lt : neg19 (inv19 (b0 + 1)) < 19 := neg19_lt _
      simp only [isCanonSL2, isSL2, isValid, isPosSign, Bool.and_eq_true,
                 Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, hc_lt⟩, hd⟩, ?_⟩, Or.inr ⟨⟨trivial, by omega⟩, by omega⟩⟩
      rw [Nat.zero_mul, Nat.zero_mod,
          mod_add_cong _ (neg19 ((b0 + 1) * inv19 (b0 + 1))) 1 1
            ((neg19_mul_right _ _).trans (neg19_mod_eq _).symm) rfl,
          ← neg19_mod ((b0 + 1) * inv19 (b0 + 1)), hi]
      rfl
    · simp only [caseB, List.mem_flatMap, List.mem_map, List.mem_range] at hB
      obtain ⟨a0, ha0, c, hc, rfl⟩ := hB
      have hi := mul_inv19 (a0 + 1) (by omega) (by omega)
      simp only [isCanonSL2, isSL2, isValid, isPosSign, Bool.and_eq_true,
                 Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, hc⟩, inv19_lt _⟩, ?_⟩, Or.inl ⟨by omega, by omega⟩⟩
      simpa using hi
    · simp only [caseC, List.mem_flatMap, List.mem_map, List.mem_range] at hC
      obtain ⟨a0, ha0, b0, hb0, d, hd, rfl⟩ := hC
      simp only [isCanonSL2, isSL2, isValid, isPosSign, Bool.and_eq_true,
                 Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, Nat.mod_lt _ (by omega)⟩, hd⟩, ?_⟩,
              Or.inl ⟨by omega, by omega⟩⟩
      rw [mod_add_cong _ ((a0 + 1) * d + 18) 1 1
            (cancel_inv19_right (b0 + 1) ((a0 + 1) * d + 18) (by omega) (by omega)) rfl]
      omega
  · intro hm
    have ⟨ha, hb, hc, hd⟩ := isValid_bounds (isValid_of_isSL2 (isSL2_of_isCanonSL2 hm))
    have hdet := det_of_isSL2 (isSL2_of_isCanonSL2 hm)
    have hpos := isPosSign_of_isCanonSL2 hm
    simp only [allCanonSL2, List.mem_append, caseA, caseB, caseC,
               List.mem_flatMap, List.mem_map, List.mem_range]
    simp only [isPosSign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpos
    rcases hpos with ⟨ha0, ha10⟩ | ⟨⟨ha0, hb0⟩, hb10⟩
    · by_cases hbz : m.b = 0
      · left; right
        refine ⟨m.a - 1, by omega, m.c, hc, ?_⟩
        have had : (m.a * m.d) % 19 = 1 := by simp [hbz] at hdet; exact hdet
        have hd_eq : m.d = inv19 m.a := by
          have hi := mul_inv19 m.a ha0 (by omega)
          have := mod19_cancel_left m.a m.d (inv19 m.a) ha0 (by omega) (inv19_lt _) (by rw [had, hi])
          rw [Nat.mod_eq_of_lt hd] at this; exact this
        have ha_eq : m.a - 1 + 1 = m.a := by omega
        apply mat_ext <;> simp [ha_eq, hbz, hd_eq]
      · right
        refine ⟨m.a - 1, by omega, m.b - 1, by omega, m.d, hd, ?_⟩
        have hbc : (m.b * m.c) % 19 = (m.b * (((m.a * m.d + 18) * inv19 m.b) % 19)) % 19 := by
          rw [cancel_inv19_right m.b (m.a * m.d + 18) (by omega) hb]
          omega
        have hc_eq : m.c = ((m.a * m.d + 18) * inv19 m.b) % 19 := by
          have := mod19_cancel_left m.b m.c (((m.a * m.d + 18) * inv19 m.b) % 19)
                    (by omega) hb (Nat.mod_lt _ (by omega)) hbc
          rw [Nat.mod_eq_of_lt hc] at this; exact this
        have ha_eq : m.a - 1 + 1 = m.a := by omega
        have hb_eq : m.b - 1 + 1 = m.b := by omega
        apply mat_ext <;> simp [ha_eq, hb_eq, hc_eq]
    · left; left
      refine ⟨m.b - 1, by omega, m.d, hd, ?_⟩
      have hbc : (m.b * m.c) % 19 = (m.b * neg19 (inv19 m.b)) % 19 := by
        have hi := mul_inv19 m.b hb0 (by omega)
        rw [neg19_mul_right, ← neg19_mod (m.b * inv19 m.b), hi]
        have : (m.b * m.c + 1) % 19 = 0 := by simp [ha0] at hdet; exact hdet.symm
        change (m.b * m.c) % 19 = 18
        omega
      have hc_eq : m.c = neg19 (inv19 m.b) := by
        have := mod19_cancel_left m.b m.c (neg19 (inv19 m.b)) hb0 (by omega) (neg19_lt _) hbc
        rw [Nat.mod_eq_of_lt hc] at this; exact this
      have hb_eq : m.b - 1 + 1 = m.b := by omega
      apply mat_ext <;> simp [ha0, hb_eq, hc_eq]

/-! ## 5. Exact parameterization of all `171` involutions -/

/-- Closed-form indexing of the `171` canonical traceless matrices in `SL(2, 19)`:
    - `idx ∈ 0..8`: `a = 0, b = idx + 1`
    - `idx ∈ 9..170`: `a = (idx - 9) / 18 + 1, b = (idx - 9) % 18 + 1`. -/
def invOf (idx : Nat) : Mat2 :=
  if idx < 9 then
    let b := idx + 1
    ⟨0, b, neg19 (inv19 b), 0⟩
  else
    let a := (idx - 9) / 18 + 1
    let b := (idx - 9) % 18 + 1
    ⟨a, b, ((a * a + 1) * neg19 (inv19 b)) % 19, neg19 a⟩

/-- Inverse index map for canonical traceless matrices in `SL(2, 19)`. -/
def invIdx (m : Mat2) : Nat :=
  if m.a == 0 then m.b - 1 else 9 + (m.a - 1) * 18 + (m.b - 1)

theorem invIdx_lt {m : Mat2} (hm : isCanonSL2 m = true) (htr : tr19 m = 0) :
    invIdx m < 171 := by
  have ⟨ha, hb, _, _⟩ := isValid_bounds (isValid_of_isSL2 (isSL2_of_isCanonSL2 hm))
  have hpos := isPosSign_of_isCanonSL2 hm
  simp only [isPosSign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpos
  unfold invIdx
  rcases hpos with ⟨ha0, ha10⟩ | ⟨⟨ha0, hb0⟩, hb10⟩
  · have hb_ne : m.b ≠ 0 := by
      intro hbz
      have hdet := det_of_isSL2 (isSL2_of_isCanonSL2 hm)
      have hda : m.d = neg19 m.a := by simp [tr19] at htr; unfold neg19; omega
      have hsq : (m.a * m.a + 1) % 19 = 0 := by
        rw [hbz, Nat.zero_mul, hda, neg19_mul_right] at hdet
        have hsum : (m.a * m.a + neg19 (m.a * m.a)) % 19 = 0 := neg19_add_eq _
        omega
      exact a_sq_add_one_ne_zero m.a ha hsq
    have : (m.a == 0) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]; omega
  · simp [ha0]; omega

theorem invOf_invIdx {m : Mat2} (hm : isCanonSL2 m = true) (htr : tr19 m = 0) :
    invOf (invIdx m) = m := by
  have ⟨ha, hb, hc, hd⟩ := isValid_bounds (isValid_of_isSL2 (isSL2_of_isCanonSL2 hm))
  have hdet := det_of_isSL2 (isSL2_of_isCanonSL2 hm)
  have hpos := isPosSign_of_isCanonSL2 hm
  have hda : m.d = neg19 m.a := by simp [tr19] at htr; unfold neg19; omega
  simp only [isPosSign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpos
  unfold invOf invIdx
  rcases hpos with ⟨ha0, ha10⟩ | ⟨⟨ha0, hb0⟩, hb10⟩
  · have hb_ne : m.b ≠ 0 := by
      intro hbz
      have hsq : (m.a * m.a + 1) % 19 = 0 := by
        rw [hbz, Nat.zero_mul, hda, neg19_mul_right] at hdet
        have hsum : (m.a * m.a + neg19 (m.a * m.a)) % 19 = 0 := neg19_add_eq _
        omega
      exact a_sq_add_one_ne_zero m.a ha hsq
    have hnotz : (m.a == 0) = false := by simp; omega
    have hidx : ¬ (9 + (m.a - 1) * 18 + (m.b - 1) < 9) := by omega
    have hdiv : (9 + (m.a - 1) * 18 + (m.b - 1) - 9) / 18 + 1 = m.a := by omega
    have hmod : (9 + (m.a - 1) * 18 + (m.b - 1) - 9) % 18 + 1 = m.b := by omega
    simp only [hnotz, Bool.false_eq_true, ite_false, hidx, hdiv, hmod]
    have hbc : (m.b * m.c) % 19 = (m.b * (((m.a * m.a + 1) * neg19 (inv19 m.b)) % 19)) % 19 := by
      have hneg : (m.b * (((m.a * m.a + 1) * neg19 (inv19 m.b)) % 19)) % 19 =
          neg19 (m.a * m.a + 1) := by
        rw [mul_mod_right, Nat.mul_comm m.b, Nat.mul_assoc]
        have hstep : (inv19 m.b * m.b) % 19 = 1 := by
          rw [Nat.mul_comm]; exact mul_inv19 m.b (by omega) hb
        have h1 : (neg19 (inv19 m.b) * m.b) % 19 = neg19 1 := by
          rw [neg19_mul_left, ← neg19_mod (inv19 m.b * m.b), hstep]
        rw [mod_mul_cong (m.a * m.a + 1) (m.a * m.a + 1) _ (neg19 1) rfl
              (h1.trans (neg19_mod_eq 1).symm),
            neg19_mul_right, Nat.mul_one]
      rw [hneg]
      rw [hda, neg19_mul_right] at hdet
      have hsum : (m.a * m.a + neg19 (m.a * m.a)) % 19 = 0 := neg19_add_eq _
      have hsum2 : (m.a * m.a + 1 + neg19 (m.a * m.a + 1)) % 19 = 0 := neg19_add_eq _
      omega
    have hc_eq : ((m.a * m.a + 1) * neg19 (inv19 m.b)) % 19 = m.c := by
      have := mod19_cancel_left m.b m.c (((m.a * m.a + 1) * neg19 (inv19 m.b)) % 19)
                (by omega) hb (Nat.mod_lt _ (by omega)) hbc
      rw [Nat.mod_eq_of_lt hc] at this; exact this.symm
    apply mat_ext <;> simp [hc_eq, hda]
  · have hidx : m.b - 1 < 9 := by omega
    have hb_eq : m.b - 1 + 1 = m.b := by omega
    simp only [ha0, beq_self_eq_true, ite_true, hidx, hb_eq]
    have hbc : (m.b * m.c) % 19 = (m.b * neg19 (inv19 m.b)) % 19 := by
      have hi := mul_inv19 m.b hb0 (by omega)
      rw [neg19_mul_right, ← neg19_mod (m.b * inv19 m.b), hi]
      have : (m.b * m.c + 1) % 19 = 0 := by simp [ha0] at hdet; exact hdet.symm
      change (m.b * m.c) % 19 = 18
      omega
    have hc_eq : neg19 (inv19 m.b) = m.c := by
      have := mod19_cancel_left m.b m.c (neg19 (inv19 m.b)) hb0 (by omega) (neg19_lt _) hbc
      rw [Nat.mod_eq_of_lt hc] at this; exact this.symm
    have hd0 : m.d = 0 := by rw [hda, ha0]; rfl
    apply mat_ext <;> simp [ha0, hc_eq, hd0]

/-! ## 6. 2-torsion semicharacters and elementary order reductions -/

/-- A 2-torsion semicharacter on `PSL(2, 19)`, encoded additively in `𝔽₂` (`Bool`),
    corresponding directly to `g ↦ (-1)^(if f g then 1 else 0) ∈ {±1} ⊂ ℂ*`. -/
def IsTwoTorsionSemichar (f : Mat2 → Bool) : Prop :=
  ∀ a b, isCanonSL2 a = true → isCanonSL2 b = true →
    pmul a b = pmul b a → f (pmul a b) = Bool.xor (f a) (f b)

theorem f_one {f : Mat2 → Bool} (hf : IsTwoTorsionSemichar f) : f oneM = false := by
  have h := hf oneM oneM isCanonSL2_oneM isCanonSL2_oneM rfl
  rw [pmul_one_left isCanonSL2_oneM] at h
  cases hx : f oneM <;> simp [hx] at h
  rfl

theorem f_ppow {f : Mat2 → Bool} (hf : IsTwoTorsionSemichar f) {g : Mat2}
    (hg : isCanonSL2 g = true) : ∀ k : Nat, f (ppow g k) = if k % 2 == 1 then f g else false
  | 0 => by simp [ppow, f_one hf]
  | k + 1 => by
      have hcomm : pmul (ppow g k) g = pmul g (ppow g k) := by
        simpa [ppow, pmul_one_left hg] using ppow_comm hg k 1
      have hstep := hf (ppow g k) g (isCanonSL2_ppow hg k) hg hcomm
      rw [ppow, hstep, f_ppow hf hg k]
      by_cases hpar : k % 2 = 1
      · have hnext : (k + 1) % 2 ≠ 1 := by omega
        simp [hpar, hnext]
      · have hnext : (k + 1) % 2 = 1 := by omega
        simp [hpar, hnext]

theorem f_eq_false_of_odd_pow {f : Mat2 → Bool} (hf : IsTwoTorsionSemichar f) {g : Mat2}
    (hg : isCanonSL2 g = true) {k : Nat} (hodd : k % 2 = 1) (hpow : ppow g k = oneM) :
    f g = false := by
  have h := f_ppow hf hg k
  rw [hpow, f_one hf] at h
  simpa [hodd] using h.symm

theorem f_eq_f_ppow5_of_pow10 {f : Mat2 → Bool} (hf : IsTwoTorsionSemichar f) {g : Mat2}
    (hg : isCanonSL2 g = true) (h10 : ppow g 10 = oneM) :
    f g = f (ppow g 5) := by
  have h6_ord : ppow (ppow g 6) 5 = oneM := by
    rw [ppow_mul hg 6 5]
    change ppow g (10 * 3) = oneM
    rw [← ppow_mul hg 10 3, h10]
    simp [ppow, pmul_one_left isCanonSL2_oneM]
  have hf6 : f (ppow g 6) = false :=
    f_eq_false_of_odd_pow hf (isCanonSL2_ppow hg 6) (by decide) h6_ord
  have h11 : ppow g 11 = g := by
    change ppow g (10 + 1) = g
    rw [ppow_add hg 10 1, h10, pmul_one_left (isCanonSL2_ppow hg 1)]
    simp [ppow, pmul_one_left hg]
  have hg_eq : pmul (ppow g 5) (ppow g 6) = g := by
    rw [← ppow_add hg 5 6]
    exact h11
  have h := hf (ppow g 5) (ppow g 6) (isCanonSL2_ppow hg 5) (isCanonSL2_ppow hg 6) (ppow_comm hg 5 6)
  rw [hg_eq, hf6, Bool.xor_false] at h
  exact h

/-! ## 7. Verified `171 × 171` `𝔽₂` certificate from `psl2_19_cert.txt` -/

/-- The `171` selected commuting involution triples `(i, j, k)` satisfying
    `invOf i · invOf j = invOf j · invOf i = invOf k`, split into `9` chunks of `19`. -/
def triples0 : List (Nat × Nat × Nat) := [
  (0, 14, 116), (0, 21, 99), (0, 47, 60), (0, 124, 146), (0, 127, 141),
  (1, 15, 100), (1, 20, 115), (1, 50, 57), (1, 119, 148), (1, 132, 139),
  (2, 9, 101), (2, 26, 114), (2, 53, 54), (2, 121, 151), (2, 130, 136),
  (3, 13, 113), (3, 22, 102), (3, 51, 56), (3, 122, 143)
]
def triples1 : List (Nat × Nat × Nat) := [
  (3, 129, 144), (4, 16, 103), (4, 19, 112), (4, 48, 59), (4, 118, 137),
  (4, 133, 150), (5, 10, 104), (5, 25, 111), (5, 45, 62), (5, 125, 138),
  (5, 126, 149), (6, 12, 110), (6, 23, 105), (6, 46, 61), (6, 117, 145),
  (6, 134, 142), (7, 17, 106), (7, 18, 109), (7, 49, 58)
]
def triples2 : List (Nat × Nat × Nat) := [
  (7, 123, 135), (7, 128, 152), (8, 11, 107), (8, 24, 108), (8, 52, 55),
  (8, 120, 140), (8, 131, 147), (9, 16, 74), (9, 20, 73), (9, 86, 117),
  (9, 98, 122), (10, 13, 65), (10, 24, 67), (10, 92, 118), (10, 97, 128),
  (11, 13, 79), (11, 25, 76), (11, 96, 134), (11, 98, 119)
]
def triples3 : List (Nat × Nat × Nat) := [
  (12, 18, 68), (12, 21, 72), (12, 85, 120), (12, 95, 121), (13, 91, 121),
  (13, 94, 127), (14, 18, 77), (14, 23, 71), (14, 93, 133), (14, 97, 122),
  (15, 16, 63), (15, 26, 70), (15, 84, 123), (15, 92, 120), (16, 90, 124),
  (16, 91, 126), (17, 21, 66), (17, 23, 75), (17, 90, 132)
]
def triples4 : List (Nat × Nat × Nat) := [
  (17, 96, 125), (18, 83, 126), (18, 89, 119), (19, 20, 80), (19, 26, 69),
  (19, 88, 125), (19, 89, 127), (20, 87, 131), (20, 95, 128), (21, 82, 129),
  (21, 86, 118), (22, 24, 64), (22, 25, 78), (22, 85, 124), (22, 88, 130),
  (23, 84, 130), (23, 94, 131), (24, 81, 132), (24, 83, 117)
]
def triples5 : List (Nat × Nat × Nat) := [
  (25, 82, 123), (25, 87, 133), (26, 81, 129), (27, 47, 155), (27, 51, 160),
  (27, 70, 105), (27, 80, 111), (27, 135, 147), (28, 50, 158), (28, 58, 168),
  (28, 78, 112), (28, 79, 105), (28, 136, 141), (29, 46, 157), (29, 53, 161),
  (29, 67, 100), (29, 78, 99), (29, 135, 137), (30, 53, 165)
]
def triples6 : List (Nat × Nat × Nat) := [
  (30, 56, 164), (30, 75, 107), (30, 77, 112), (30, 138, 148), (31, 59, 167),
  (31, 60, 154), (31, 64, 114), (31, 76, 106), (31, 139, 142), (32, 48, 162),
  (32, 62, 170), (32, 72, 102), (32, 75, 100), (32, 136, 140), (33, 46, 154),
  (33, 55, 170), (33, 74, 113), (33, 80, 109), (33, 141, 149)
]
def triples7 : List (Nat × Nat × Nat) := [
  (34, 49, 157), (34, 62, 159), (34, 69, 116), (34, 73, 107), (34, 142, 143),
  (35, 50, 167), (35, 52, 160), (35, 72, 101), (35, 77, 104), (35, 137, 143),
  (36, 55, 163), (36, 57, 156), (36, 66, 111), (36, 71, 114), (36, 144, 150),
  (37, 45, 164), (37, 58, 166), (37, 70, 108), (37, 74, 99)
]
def triples8 : List (Nat × Nat × Nat) := [
  (37, 144, 145), (38, 52, 153), (38, 61, 169), (38, 63, 106), (38, 138, 146),
  (39, 45, 153), (39, 59, 161), (39, 71, 113), (40, 47, 169), (41, 51, 159),
  (41, 54, 158), (42, 54, 162), (43, 49, 155), (43, 57, 165), (44, 56, 163),
  (45, 101, 132), (46, 103, 119), (48, 108, 122), (63, 68, 170)
]

def selectedTriples : List (Nat × Nat × Nat) :=
  triples0 ++ triples1 ++ triples2 ++ triples3 ++ triples4 ++ triples5 ++ triples6 ++ triples7 ++ triples8

/-- Bitmask of triple `(i, j, k)` over `𝔽₂`. -/
def tripleMask (t : Nat × Nat × Nat) : Nat :=
  let (i, j, k) := t
  ((1 <<< i) ^^^ (1 <<< j)) ^^^ (1 <<< k)

def masks0 : List Nat := [
  0x0000000000000100000000000000000000000004001, 0x0000000000000000008000000000000000000200001, 0x0000000000000000000000000001000800000000001,
  0x0000004000010000000000000000000000000000001, 0x0000000200080000000000000000000000000000001, 0x0000000000000000010000000000000000000008002,
  0x0000000000000080000000000000000000000100002, 0x0000000000000000000000000000204000000000002, 0x0000010000000800000000000000000000000000002,
  0x0000000081000000000000000000000000000000002, 0x0000000000000000020000000000000000000000204, 0x0000000000000040000000000000000000004000004,
  0x0000000000000000000000000000060000000000004, 0x0000080000002000000000000000000000000000004, 0x0000000010400000000000000000000000000000004,
  0x0000000000000020000000000000000000000002008, 0x0000000000000000040000000000000000000400008, 0x0000000000000000000000000000108000000000008,
  0x0000000800004000000000000000000000000000008
]
def masks1 : List Nat := [
  0x0000001000200000000000000000000000000000008, 0x0000000000000000080000000000000000000010010, 0x0000000000000010000000000000000000000080010,
  0x0000000000000000000000000000801000000000010, 0x0000000020000400000000000000000000000000010, 0x0000040002000000000000000000000000000000010,
  0x0000000000000000100000000000000000000000420, 0x0000000000000008000000000000000000002000020, 0x0000000000000000000000000004000200000000020,
  0x0000000040020000000000000000000000000000020, 0x0000020000040000000000000000000000000000020, 0x0000000000000004000000000000000000000001040,
  0x0000000000000000200000000000000000000800040, 0x0000000000000000000000000002000400000000040, 0x0000002000000200000000000000000000000000040,
  0x0000000404000000000000000000000000000000040, 0x0000000000000000400000000000000000000020080, 0x0000000000000002000000000000000000000040080,
  0x0000000000000000000000000000402000000000080
]
def masks2 : List Nat := [
  0x0000000008008000000000000000000000000000080, 0x0000100000100000000000000000000000000000080, 0x0000000000000000800000000000000000000000900,
  0x0000000000000001000000000000000000001000100, 0x0000000000000000000000000000090000000000100, 0x0000000100001000000000000000000000000000100,
  0x0000008000800000000000000000000000000000100, 0x0000000000000000000000004000000000000010200, 0x0000000000000000000000002000000000000100200,
  0x0000000000000200000004000000000000000000200, 0x0000000000004000004000000000000000000000200, 0x0000000000000000000000000020000000000002400,
  0x0000000000000000000000000080000000001000400, 0x0000000000000400000100000000000000000000400, 0x0000000000100000002000000000000000000000400,
  0x0000000000000000000000080000000000000002800, 0x0000000000000000000000010000000000002000800, 0x0000000004000000001000000000000000000000800,
  0x0000000000000800004000000000000000000000800
]
def masks3 : List Nat := [
  0x0000000000000000000000000100000000000041000, 0x0000000000000000000000001000000000000201000, 0x0000000000001000000002000000000000000001000,
  0x0000000000002000000800000000000000000001000, 0x0000000000002000000080000000000000000002000, 0x0000000000080000000400000000000000000002000,
  0x0000000000000000000000020000000000000044000, 0x0000000000000000000000000800000000000804000, 0x0000000002000000000200000000000000000004000,
  0x0000000000004000002000000000000000000004000, 0x0000000000000000000000000008000000000018000, 0x0000000000000000000000000400000000004008000,
  0x0000000000008000000001000000000000000008000, 0x0000000000001000000100000000000000000008000, 0x0000000000010000000040000000000000000010000,
  0x0000000000040000000080000000000000000010000, 0x0000000000000000000000000040000000000220000, 0x0000000000000000000000008000000000000820000,
  0x0000000001000000000040000000000000000020000
]
def masks4 : List Nat := [
  0x0000000000020000001000000000000000000020000, 0x0000000000040000000000800000000000000040000, 0x0000000000000800000020000000000000000040000,
  0x0000000000000000000000100000000000000180000, 0x0000000000000000000000000200000000004080000, 0x0000000000020000000010000000000000000080000,
  0x0000000000080000000020000000000000000080000, 0x0000000000800000000008000000000000000100000, 0x0000000000100000000800000000000000000100000,
  0x0000000000200000000000400000000000000200000, 0x0000000000000400000004000000000000000200000, 0x0000000000000000000000000010000000001400000,
  0x0000000000000000000000040000000000002400000, 0x0000000000010000000002000000000000000400000, 0x0000000000400000000010000000000000000400000,
  0x0000000000400000000001000000000000000800000, 0x0000000000800000000400000000000000000800000, 0x0000000001000000000000200000000000001000000,
  0x0000000000000200000000800000000000001000000
]
def masks5 : List Nat := [
  0x0000000000008000000000400000000000002000000, 0x0000000002000000000008000000000000002000000, 0x0000000000200000000000200000000000004000000,
  0x0000800000000000000000000000000800008000000, 0x0010000000000000000000000000008000008000000, 0x0000000000000000200000000400000000008000000,
  0x0000000000000008000000100000000000008000000, 0x0000008008000000000000000000000000008000000, 0x0004000000000000000000000000004000010000000,
  0x1000000000000000000000000000400000010000000, 0x0000000000000010000000040000000000010000000, 0x0000000000000000200000080000000000010000000,
  0x0000000210000000000000000000000000010000000, 0x0002000000000000000000000000000400020000000, 0x0020000000000000000000000000020000020000000,
  0x0000000000000000010000000080000000020000000, 0x0000000000000000008000040000000000020000000, 0x0000000028000000000000000000000000020000000,
  0x0200000000000000000000000000020000040000000
]
def masks6 : List Nat := [
  0x0100000000000000000000000000100000040000000, 0x0000000000000000800000008000000000040000000, 0x0000000000000010000000020000000000040000000,
  0x0000010040000000000000000000000000040000000, 0x0800000000000000000000000000800000080000000, 0x0000400000000000000000000001000000080000000,
  0x0000000000000040000000000010000000080000000, 0x0000000000000000400000010000000000080000000, 0x0000000480000000000000000000000000080000000,
  0x0040000000000000000000000000001000100000000, 0x4000000000000000000000000004000000100000000, 0x0000000000000000040000001000000000100000000,
  0x0000000000000000010000008000000000100000000, 0x0000000110000000000000000000000000100000000, 0x0000400000000000000000000000000400200000000,
  0x4000000000000000000000000000080000200000000, 0x0000000000000020000000004000000000200000000, 0x0000000000000002000000100000000000200000000,
  0x0000020200000000000000000000000000200000000
]
def masks7 : List Nat := [
  0x0002000000000000000000000000002000400000000, 0x0008000000000000000000000004000000400000000, 0x0000000000000100000000000200000000400000000,
  0x0000000000000000800000002000000000400000000, 0x0000000c00000000000000000000000000400000000, 0x0800000000000000000000000000004000800000000,
  0x0010000000000000000000000000010000800000000, 0x0000000000000000020000001000000000800000000, 0x0000000000000000100000020000000000800000000,
  0x0000000820000000000000000000000000800000000, 0x0080000000000000000000000000080001000000000, 0x0001000000000000000000000000200001000000000,
  0x0000000000000008000000000040000001000000000, 0x0000000000000040000000000800000001000000000, 0x0000041000000000000000000000000001000000000,
  0x0100000000000000000000000000000202000000000, 0x0400000000000000000000000000400002000000000, 0x0000000000000001000000000400000002000000000,
  0x0000000000000000008000004000000002000000000
]
def masks8 : List Nat := [
  0x0000003000000000000000000000000002000000000, 0x0000200000000000000000000000010004000000000, 0x2000000000000000000000000002000004000000000,
  0x0000000000000000400000000008000004000000000, 0x0000004040000000000000000000000004000000000, 0x0000200000000000000000000000000208000000000,
  0x0020000000000000000000000000800008000000000, 0x0000000000000020000000000800000008000000000, 0x2000000000000000000000000000000810000000000,
  0x0008000000000000000000000000008020000000000, 0x0004000000000000000000000000040020000000000, 0x0040000000000000000000000000040040000000000,
  0x0000800000000000000000000000002080000000000, 0x0200000000000000000000000000200080000000000, 0x0080000000000000000000000000100100000000000,
  0x0000000001000000020000000000000200000000000, 0x0000000000000800080000000000000400000000000, 0x0000000000004001000000000000001000000000000,
  0x4000000000000000000000000108000000000000000
]

private theorem masks0_eq : masks0 = triples0.map tripleMask := by rfl
private theorem masks1_eq : masks1 = triples1.map tripleMask := by rfl
private theorem masks2_eq : masks2 = triples2.map tripleMask := by rfl
private theorem masks3_eq : masks3 = triples3.map tripleMask := by rfl
private theorem masks4_eq : masks4 = triples4.map tripleMask := by rfl
private theorem masks5_eq : masks5 = triples5.map tripleMask := by rfl
private theorem masks6_eq : masks6 = triples6.map tripleMask := by rfl
private theorem masks7_eq : masks7 = triples7.map tripleMask := by rfl
private theorem masks8_eq : masks8 = triples8.map tripleMask := by rfl

def tripleMasks : List Nat :=
  masks0 ++ masks1 ++ masks2 ++ masks3 ++ masks4 ++ masks5 ++ masks6 ++ masks7 ++ masks8

theorem tripleMasks_eq_map : tripleMasks = selectedTriples.map tripleMask := by
  simp only [tripleMasks, selectedTriples, List.map_append]
  rw [masks0_eq, masks1_eq, masks2_eq, masks3_eq, masks4_eq, masks5_eq, masks6_eq, masks7_eq, masks8_eq]

/-- Check a single triple `(i, j, k)` directly in `PSL(2, 19)`. -/
def checkTriple (t : Nat × Nat × Nat) : Bool :=
  let (i, j, k) := t
  let a := invOf i
  let b := invOf j
  let c := invOf k
  (i < 171) && (j < 171) && (k < 171) &&
  isCanonSL2 a && isCanonSL2 b && isCanonSL2 c &&
  (pmul a b == pmul b a) && (pmul a b == c)

private theorem triples0_valid : triples0.all checkTriple = true := by rfl
private theorem triples1_valid : triples1.all checkTriple = true := by rfl
private theorem triples2_valid : triples2.all checkTriple = true := by rfl
private theorem triples3_valid : triples3.all checkTriple = true := by rfl
private theorem triples4_valid : triples4.all checkTriple = true := by rfl
private theorem triples5_valid : triples5.all checkTriple = true := by rfl
private theorem triples6_valid : triples6.all checkTriple = true := by rfl
private theorem triples7_valid : triples7.all checkTriple = true := by rfl
private theorem triples8_valid : triples8.all checkTriple = true := by rfl

theorem all_triples_valid : selectedTriples.all checkTriple = true := by
  simp only [selectedTriples, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨triples0_valid, triples1_valid⟩, triples2_valid⟩, triples3_valid⟩, triples4_valid⟩, triples5_valid⟩, triples6_valid⟩, triples7_valid⟩, triples8_valid⟩

/-- The `171` rows of `C = B⁻¹` over `𝔽₂`, stored as `171`-bit `Nat` masks
    in `19` chunks of `9` rows each. -/
def rows0 : List Nat := [
  0x036005031fd01ae98c6f7e7ecd0cc08f2503a02dd87, 0x0066b10264af755e8b083e44c980d458c5286af1a12, 0x006c11c2554627d2e83f72e68c04c68604abb835920,
  0x000ab1a2818a324c64be6aeea898c641852b723c932, 0x006725017d2514c6e82a9b119b434b44604b0265c09, 0x000aa5a1a94603d8a1b3a1d5bedf898234cb58f4523,
  0x036aa9032fbf4b69ea6ec6324690129ac18b60797a5, 0x036aa50536392b71ea6a324d8998ce04f4494029594, 0x00000904a9233254c280891912435f5244cbc034923
]
def rows1 : List Nat := [
  0x006d9dc154c67552283f3bcf55cf9d943561983162a, 0x000b29a198cc624c62b360f56014ce4491c812a4709, 0x000abd02b00c60c0c2a2044c0598169ea02860e8232,
  0x03601d6507dc1ae5ec63fd6cbb57c349b52bcae9586, 0x000005a2992563d462993399bd479fd464cbb8a0311, 0x0361856306501af12a6e1f0af9db511a3480aa2958c,
  0x0066bda27ca9154a883ffbbbbbc78906f1e07261811, 0x006d91616580265eeb0c62232580ded005628aedd2a, 0x036005c32e9679e5497308dc001416503180b2f1685
]
def rows2 : List Nat := [
  0x036ab1c036f94ae5ea7bd6a0468412dec1a95261bb4, 0x00673dc14d23464aeb1540ff88140a0260625235f09, 0x006d91a464ca254a2e10a4812298cc0b8561983500a,
  0x036b29c6077f79e52f76bccf0300dc59d4cb78f529e, 0x000011c480a960d4679471a3d9538f41d1e0d264a20, 0x03619da6371628698a7b97cdfbcf5d1e3063b8350ac,
  0x00019d0199e353c0618cda7fca880a0461e280b8f1b, 0x00018501812f524cc485dc67cf840ac9e4ca8030f0a, 0x006c05c2658044de4b193380dc4f83c03502f8e9a32
]
def rows3 : List Nat := [
  0x00018cc501803294a23399c4dbd74542350252c452a, 0x00018c0531806014802e662a0580c4ce3503000462a, 0x000ab8001929519c00087f75d8db995ec4e28a8ca31,
  0x000b2c6300af0398c32a1244ac000282f500aa18d38, 0x000198c5298c4018a53ee2ba4390c00381ab1200e29, 0x000194c501823198c03f5aeec99c1610352b125440a,
  0x000ab8a029a90294c514009b65901ad3d1e3d848123, 0x000ab8633923028c060d121b608c185744e3a0d8d31, 0x000ab8a1012331800315088a619c0402502a9218c12
]
def rows4 : List Nat := [
  0x00000c85018051940333c9a1524f4942354a52c0e32, 0x000b286529e93000602a9b5dbe435f90c1cbca0441b, 0x00010c0501866180c02aa309174b8f8231cb0a5462a,
  0x0002acc529e96300a632d1b017db5591e503d888f03, 0x0010c06031dc7a8cc601f964bad78747851b0048306, 0x002aa9663ca900c06000503964880a86c1c86a2c803,
  0x0086b4c31921b01266101ddc11db571d702afe01411, 0x026aa9c03c6f31e0483368f5888cde14c04812f50a3, 0x0401804fa98a529804abbb1852df9111d182203471b
]
def rows5 : List Nat := [
  0x400ab10280c9515404a7496f145739d381e0aaa4a20, 0x580189a4a8ac6158619962fc610ca602c50151a4629, 0x5b6aacc2b749313d8ddcfea38a00bc5db04a3bc14a0,
  0x686d8902640327c62b2ef72b5753fdda3048607952a, 0x580189c78aa63249679c0f92d95b270b45007bf0129, 0x68018c6771894698652f860aee1c729f8182e604b18,
  0x400005a6280550c0c319aa98ae8ca2803000b8a4a31, 0x400b31c2a8a653d462bf3bd614c7e3c055287878309, 0x6806b8c629e6019e653ec2ff03107a5171e23418c11
]
def rows6 : List Nat := [
  0x686aa9047ca0264c8d01b0198f14bcd775498c2c531, 0x400b38c601856180a03fb2cf0684bc9251e3b84ca2a, 0x400ab404a98f628ca7a7c076061464c1b52bcab8303,
  0x68673d65152633c6ee27b84e279ca6c744aa8cf518a, 0x5b6b2cc2bc9f19388df63ddf50c3e90fb3493bd94bd, 0x680aac0319263300c3046c3acc10b69e5003661c923,
  0x580aa9c1a8992bd401b380dd470c7cd295499bec923, 0x5b6b20a787132a318bf7a4ce279cb498049a31dd18c, 0x400014a3298f528ca514e8baaa88b051b52b7250f03
]
def rows7 : List Nat := [
  0x000b2cc319293314633399989ec757d6f482f88c53b, 0x00018cc5194a33140618a3dc13db8545b00252dc53b, 0x000b2c0301e90198002a536cdd5351b0f503aa04418,
  0x000b2c0529e900006605b4132314ca09e54bca0441b, 0x000ab4a0012f318c033fba8aaa9cc400f02a921c812, 0x000aaca53125500006182bccfdd3f19774829888e32,
  0x000b380328a30294a00c736f545b89c25560aadc53b, 0x000ab86019295194c326c83b66880ac6c4e28a88223, 0x000018c531463298a01588c702040c0404e3121c520
]
def rows8 : List Nat := [
  0x000b34a300a36300c31541a3b8575f1061e0b21c718, 0x00000c65300c5018062f9f4e7757519bb0000004620, 0x00000ca03146530cc33359ec704f4346300312dcb00,
  0x000198651980518cc3089f11bbdb4b4e01e30ac4629, 0x000b38033123328c0627d82bca1c185744e2e0d8d38, 0x000b34a330a95014c015c9aabf5743c4f529f848e38,
  0x000194c501863298a311bdc416d78588352a525452a, 0x000ab8a029290314a03b37d5b8df8b4ac4e3d848123, 0x000aac6529e96300c505e476aa8cc609e503ca00f03
]
def rows9 : List Nat := [
  0x480aa00018aa5014a529da39071468c5d1c80a18e31, 0x4b0d8c047a556d2fc1665776d85b375c30018a0469d, 0x4b0c180763150e2f6162044741986a4a0063aa88194,
  0x4b6ab4a787d32a298dd470aaae18b493252b7855186, 0x4b06b8674af63cbb014c3b1ab95b2500552860d80a5, 0x4b6018c7ae3028bd28d5e5f7dedffdd254e0b2018a5,
  0x480ab865012a3198a5220d80754b258bd02a40d8000, 0x480b38c5306c6294603b56c48c8466ccc4a81204b0a, 0x4b618c0486f0192588c44d6a994b214861818a4dcbe
]
def rows10 : List Nat := [
  0x4b6b38c2afdf7a318dd4089a4d88749181aa38517af, 0x480b38a6306c62946015b0c6329ca644c4a8720470a, 0x480018a03183331465103dcdbdcbef4f11e3d850d32,
  0x4b6ab807865579254bd9ceed43347e5800606ac1a86, 0x4b06b46752f63cbb01483e4cac1cb49e652860d80a6, 0x4b6b2061ae951ba5eeef7e33348ffad91548004d19d,
  0x4b0c00c753d95d3bc25d1ec604847a9e954af2c0286, 0x4b0d986452935ca3a24cbb477603f99601e18adc69e, 0x480180c600053300a01d9f82da5735080000b8c4538
]
def rows11 : List Nat := [
  0x000b2cc518af630ca319c2b1ce0c1cd6f1c8d8d8f1b, 0x00000ca0180660140337c5ff72475d5e34c81890223, 0x00018c0301805280c0004929d9cb5b1231ca2004b0a,
  0x000aa06601235298032a1b4d71cb490054cba048312, 0x000ab46018a532980326f932bec3959465298988123, 0x00018c00318a6194c300c120decb47c6a5036a5022a,
  0x000b34a518a96300601551ffbd5f4f84f1e0d84c709, 0x000aa0c618af5294a3193a91898cd854c549f2d8311, 0x000ab406192f529400228d5517db49ccf4e3a0dcb11
]
def rows12 : List Nat := [
  0x0001940530c06194a30c5366d8cb55560529408c638, 0x000014c500c061940011e4edcf1cdcda34e01248e20, 0x000ab4662863518c060d3b5efdc7d1d374a4aa90223,
  0x000b20a02869519465367db2715b834bd00198c4a29, 0x000018c03006528c033fdbee1357414600295250300, 0x000ab40018af51980627597715df5995e1e0ca94a23,
  0x0000140030c6630ca3264166504b454631a940dcb12, 0x000b20a600655014a5189ac5eb1818534049f2c4a58, 0x0001806019800018a601617434d7919511830a0480a
]
def rows13 : List Nat := [
  0x4b0d8506faf65def00eade388b10604e61812a30e8f, 0x480b3101a94f515807a35d38dddf218b802bcaf4a3b, 0x480b3dc4b00953c062bf9bcedfcf3396a028d82c70a,
  0x4866a5024d2a265eed2fc676020c6649e003aa31523, 0x480b3d04a9490140028c835f8fd93990a063caa441b, 0x486c1d0754c346528822a44d8f98a88c356120f5312,
  0x4b0c0905fb7a3f6305eb8b1117df3d95d4cb0a34997, 0x4b06a9a3ca5f5c6f66d86ab96008aa4184c8b2bca85, 0x486c05047d4f24de8b2e161b04906ccea4ca4031403
]
def rows14 : List Nat := [
  0x4866a9c755ec44ca8b19d2e5071c7894c1caf8e9a20, 0x4b06b1c5cbd35f6f63d10dd5115f2b4a01e3d8783b7, 0x4b06b1c5ca5f3eefc0ffdbb2161736d290299878197,
  0x4866a5c27d2a14caee10e9b9db5beb05e4caf2f1403, 0x480b2901b0c5024007af676755d7e98d1548c06012a, 0x486729c165e014d28b32a98157d3e980554bd8ed00a,
  0x480b3d01814903d4c4a70046cd9c62c1b02a8aa012a, 0x480b3d64800563d461b7d1e7bacf2f4234e0c0e8f0a, 0x4b06bdc5e3d53dfb00ff1a8a011c6400356292280b4
]
def rows15 : List Nat := [
  0x4866ac00cd431412ef81b95c9e47f39124824a1dc03, 0x486738c3e5832592ef901581d9d32f0b11e3785180a, 0x486c1400d46a459eef89c629469c6acfe060c091632,
  0x4866a0a5d40927062a9db7ceba4fe54c900018c5120, 0x486d8c03e5e6768a4faf3e02041cb6997502e051938, 0x4866ac06e409140a2faf4f6f104f391b24c86a05c00,
  0x4866b4c6d4034586efbe73abdc53ebc524e07855e20, 0x486c14c6cc6a7692ea91dcb8478c769af4a9f251711, 0x4866aca5d549741eec9ccea327006ecdb04a5289a20
]
def rows16 : List Nat := [
  0x486c1460fca026868aae835773c32d4461e1804dd31, 0x48672c05d5491686ea84180acd8072d4a02a4a4992a, 0x4866aca0d58f4686eab714c7ad046acea1cb129170a,
  0x486720c5ccc3268649b220984590b6d3118018d9929, 0x486d8cc6d4a6269ee9b7a58a164fe7ce6500b2ddc18, 0x486c0c66fcaa47122aaa7330b9c3f116f503a01df03,
  0x486c1865fd207712899d4af6218c640654abd28d303, 0x48672cc6fc0f2692eab3f1b903ddff16a4c87293d3b, 0x486c14c0fc66159e2a95e9ff9f8ff8d66c60d851403
]
def rows17 : List Nat := [
  0x400a1dc7a9203254a29598df038c6c4264e3722c523, 0x580b3104811563cca48d6267049cbcd114e289ec70a, 0x5b6b2007b6c903a92faf676751d7f91f8548690518a,
  0x686731f014a66252ed1471ef75d3ef8571e0de35fb8, 0x580b31a4b18530c561911d89b9d73f5c01e3db28c18, 0x680000624009268ced01e020eb9cb651b481e600d32,
  0x400aacc014ac5000a319faa1ca04a806f1c8d288232, 0x400189632985625461aa335c755be7c20502ea60f1b, 0x680c00c630cf50006536bd8adbcbe30fb500be94620
]
def rows18 : List Nat := [
  0x686c1dc76581965eeb11adc59ecfebca0563722d120, 0x400b344b00053014a30c7b6e54cbf5d064a9ea8c418, 0x40019867a9206154648dd232aa146643402b60a0e3b,
  0x680d94a529490226a614d0bbaf1078d384e29e00129, 0x5b6006a795762938eddca682ee80b69f7282f1dd0a6, 0x680b34c630aa7718663a8e808f80769dd1a8741c70a,
  0x5b6aa0c78d1f792c1dd85bf555432dc1864a3bdd297, 0x5b6a6ca286954bb14bdd07c730d73b1a35513b897a6, 0x40018066280c6314652bb2546314a64180006004b09
]

def invMod2Rows : List Nat :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18

private theorem rows0_len : rows0.length = 9 := by rfl
private theorem rows1_len : rows1.length = 9 := by rfl
private theorem rows2_len : rows2.length = 9 := by rfl
private theorem rows3_len : rows3.length = 9 := by rfl
private theorem rows4_len : rows4.length = 9 := by rfl
private theorem rows5_len : rows5.length = 9 := by rfl
private theorem rows6_len : rows6.length = 9 := by rfl
private theorem rows7_len : rows7.length = 9 := by rfl
private theorem rows8_len : rows8.length = 9 := by rfl
private theorem rows9_len : rows9.length = 9 := by rfl
private theorem rows10_len : rows10.length = 9 := by rfl
private theorem rows11_len : rows11.length = 9 := by rfl
private theorem rows12_len : rows12.length = 9 := by rfl
private theorem rows13_len : rows13.length = 9 := by rfl
private theorem rows14_len : rows14.length = 9 := by rfl
private theorem rows15_len : rows15.length = 9 := by rfl
private theorem rows16_len : rows16.length = 9 := by rfl
private theorem rows17_len : rows17.length = 9 := by rfl
private theorem rows18_len : rows18.length = 9 := by rfl

/-- XOR-combine the rows of a mask list selected by the set bits of `mask`. -/
def combineRowAux : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | 0, _, acc => acc
  | mask, b :: bs, acc =>
      let acc' := if mask % 2 == 1 then acc ^^^ b else acc
      combineRowAux (mask / 2) bs acc'

private theorem combineRowAux_acc (mask : Nat) (l : List Nat) (acc : Nat) :
    combineRowAux mask l acc = acc ^^^ combineRowAux mask l 0 := by
  induction l generalizing mask acc with
  | nil => simp [combineRowAux]
  | cons b bs ih =>
    cases mask with
    | zero => simp [combineRowAux]
    | succ m =>
      simp only [combineRowAux]
      rw [ih ((m + 1) / 2), ih ((m + 1) / 2) (if (m + 1) % 2 == 1 then 0 ^^^ b else 0)]
      split <;> simp [Nat.xor_assoc]

private theorem combineRowAux_append (mask : Nat) (l₁ l₂ : List Nat) (acc : Nat) :
    combineRowAux mask (l₁ ++ l₂) acc =
    combineRowAux (mask / 2 ^ l₁.length) l₂ (combineRowAux mask l₁ acc) := by
  induction l₁ generalizing mask acc with
  | nil => simp [combineRowAux]
  | cons b bs ih =>
    cases mask with
    | zero =>
      simp only [List.cons_append, combineRowAux, List.length_cons, Nat.zero_div]
      cases l₂ <;> rfl
    | succ m =>
      simp only [List.cons_append, combineRowAux, List.length_cons]
      rw [ih ((m + 1) / 2) _]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2, ← Nat.div_div_eq_div_mul]

/-- Balanced XOR tree over the `9` blocks of `19` masks (each block runs independently from `acc = 0`). -/
def combineRowChunked (c : Nat) : Nat :=
  let a0 := combineRowAux c masks0 0
  let a1 := combineRowAux (c >>> 19) masks1 0
  let a2 := combineRowAux (c >>> 38) masks2 0
  let a3 := combineRowAux (c >>> 57) masks3 0
  let a4 := combineRowAux (c >>> 76) masks4 0
  let a5 := combineRowAux (c >>> 95) masks5 0
  let a6 := combineRowAux (c >>> 114) masks6 0
  let a7 := combineRowAux (c >>> 133) masks7 0
  let a8 := combineRowAux (c >>> 152) masks8 0
  (((a0 ^^^ a1) ^^^ (a2 ^^^ a3)) ^^^ ((a4 ^^^ a5) ^^^ (a6 ^^^ a7))) ^^^ a8

theorem combineRowChunked_eq (c : Nat) : combineRowChunked c = combineRowAux c tripleMasks 0 := by
  unfold combineRowChunked tripleMasks
  have hsh : ∀ k, c >>> k = c / 2 ^ k := fun k => Nat.shiftRight_eq_div_pow c k
  simp only [hsh]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc]
  rw [combineRowAux_append, combineRowAux_append, combineRowAux_append, combineRowAux_append,
      combineRowAux_append, combineRowAux_append, combineRowAux_append, combineRowAux_append]
  have d : ∀ a b, c / 2 ^ a / 2 ^ b = c / 2 ^ (a + b) := by
    intro a b; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have l0 : masks0.length = 19 := by rfl
  have l1 : masks1.length = 19 := by rfl
  have l2 : masks2.length = 19 := by rfl
  have l3 : masks3.length = 19 := by rfl
  have l4 : masks4.length = 19 := by rfl
  have l5 : masks5.length = 19 := by rfl
  have l6 : masks6.length = 19 := by rfl
  have l7 : masks7.length = 19 := by rfl
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, d, Nat.reduceAdd]
  symm
  rw [combineRowAux_acc (c / 2 ^ 152) masks8,
      combineRowAux_acc (c / 2 ^ 133) masks7,
      combineRowAux_acc (c / 2 ^ 114) masks6,
      combineRowAux_acc (c / 2 ^ 95) masks5,
      combineRowAux_acc (c / 2 ^ 76) masks4,
      combineRowAux_acc (c / 2 ^ 57) masks3,
      combineRowAux_acc (c / 2 ^ 38) masks2,
      combineRowAux_acc (c / 2 ^ 19) masks1]
  simp only [Nat.xor_assoc]

/-- Check a chunk of rows using the balanced chunked combiner. -/
def checkCertRowsChunk : Nat → List Nat → Bool
  | _, [] => true
  | r, c :: cs =>
      (combineRowChunked c == (1 <<< r)) && checkCertRowsChunk (r + 1) cs

private theorem checkCertRowsChunk_append (r : Nat) (l₁ l₂ : List Nat)
    (h1 : checkCertRowsChunk r l₁ = true)
    (h2 : checkCertRowsChunk (r + l₁.length) l₂ = true) :
    checkCertRowsChunk r (l₁ ++ l₂) = true := by
  induction l₁ generalizing r with
  | nil => simpa [checkCertRowsChunk] using h2
  | cons c cs ih =>
    simp only [List.cons_append, checkCertRowsChunk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (r + 1) h1.2 ?_⟩
    have : r + 1 + cs.length = r + (cs.length + 1) := by omega
    simpa [List.length_cons, this] using h2

private theorem rows0_valid : checkCertRowsChunk 0 rows0 = true := by rfl
private theorem rows1_valid : checkCertRowsChunk 9 rows1 = true := by rfl
private theorem rows2_valid : checkCertRowsChunk 18 rows2 = true := by rfl
private theorem rows3_valid : checkCertRowsChunk 27 rows3 = true := by rfl
private theorem rows4_valid : checkCertRowsChunk 36 rows4 = true := by rfl
private theorem rows5_valid : checkCertRowsChunk 45 rows5 = true := by rfl
private theorem rows6_valid : checkCertRowsChunk 54 rows6 = true := by rfl
private theorem rows7_valid : checkCertRowsChunk 63 rows7 = true := by rfl
private theorem rows8_valid : checkCertRowsChunk 72 rows8 = true := by rfl
private theorem rows9_valid : checkCertRowsChunk 81 rows9 = true := by rfl
private theorem rows10_valid : checkCertRowsChunk 90 rows10 = true := by rfl
private theorem rows11_valid : checkCertRowsChunk 99 rows11 = true := by rfl
private theorem rows12_valid : checkCertRowsChunk 108 rows12 = true := by rfl
private theorem rows13_valid : checkCertRowsChunk 117 rows13 = true := by rfl
private theorem rows14_valid : checkCertRowsChunk 126 rows14 = true := by rfl
private theorem rows15_valid : checkCertRowsChunk 135 rows15 = true := by rfl
private theorem rows16_valid : checkCertRowsChunk 144 rows16 = true := by rfl
private theorem rows17_valid : checkCertRowsChunk 153 rows17 = true := by rfl
private theorem rows18_valid : checkCertRowsChunk 162 rows18 = true := by rfl

theorem cert_len_rows : invMod2Rows.length = 171 := by
  simp only [invMod2Rows, List.length_append,
             rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len,
             rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len,
             rows12_len, rows13_len, rows14_len, rows15_len, rows16_len, rows17_len, rows18_len]

theorem cert_CB_eq_I : checkCertRowsChunk 0 invMod2Rows = true := by
  unfold invMod2Rows
  have h1_step : checkCertRowsChunk (0 + (rows0).length) rows1 = true := by
    rw [show 0 + (rows0).length = 9 from by simp only [rows0_len]]
    exact rows1_valid
  have m1 := checkCertRowsChunk_append 0 (rows0) rows1 rows0_valid h1_step
  have h2_step : checkCertRowsChunk (0 + (rows0 ++ rows1).length) rows2 = true := by
    rw [show 0 + (rows0 ++ rows1).length = 18 from by simp only [List.length_append, rows0_len, rows1_len]]
    exact rows2_valid
  have m2 := checkCertRowsChunk_append 0 (rows0 ++ rows1) rows2 m1 h2_step
  have h3_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2).length) rows3 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2).length = 27 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len]]
    exact rows3_valid
  have m3 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2) rows3 m2 h3_step
  have h4_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3).length) rows4 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3).length = 36 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len]]
    exact rows4_valid
  have m4 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3) rows4 m3 h4_step
  have h5_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4).length) rows5 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4).length = 45 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len]]
    exact rows5_valid
  have m5 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4) rows5 m4 h5_step
  have h6_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5).length) rows6 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5).length = 54 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len]]
    exact rows6_valid
  have m6 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5) rows6 m5 h6_step
  have h7_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6).length) rows7 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6).length = 63 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len]]
    exact rows7_valid
  have m7 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6) rows7 m6 h7_step
  have h8_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7).length) rows8 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7).length = 72 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len]]
    exact rows8_valid
  have m8 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7) rows8 m7 h8_step
  have h9_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8).length) rows9 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8).length = 81 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len]]
    exact rows9_valid
  have m9 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8) rows9 m8 h9_step
  have h10_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9).length) rows10 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9).length = 90 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len]]
    exact rows10_valid
  have m10 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9) rows10 m9 h10_step
  have h11_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10).length) rows11 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10).length = 99 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len]]
    exact rows11_valid
  have m11 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10) rows11 m10 h11_step
  have h12_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11).length) rows12 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11).length = 108 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len]]
    exact rows12_valid
  have m12 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11) rows12 m11 h12_step
  have h13_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12).length) rows13 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12).length = 117 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len]]
    exact rows13_valid
  have m13 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12) rows13 m12 h13_step
  have h14_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13).length) rows14 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13).length = 126 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len, rows13_len]]
    exact rows14_valid
  have m14 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13) rows14 m13 h14_step
  have h15_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14).length) rows15 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14).length = 135 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len, rows13_len, rows14_len]]
    exact rows15_valid
  have m15 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14) rows15 m14 h15_step
  have h16_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15).length) rows16 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15).length = 144 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len, rows13_len, rows14_len, rows15_len]]
    exact rows16_valid
  have m16 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15) rows16 m15 h16_step
  have h17_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16).length) rows17 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16).length = 153 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len, rows13_len, rows14_len, rows15_len, rows16_len]]
    exact rows17_valid
  have m17 := checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16) rows17 m16 h17_step
  have h18_step : checkCertRowsChunk (0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17).length) rows18 = true := by
    rw [show 0 + (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17).length = 162 from by simp only [List.length_append, rows0_len, rows1_len, rows2_len, rows3_len, rows4_len, rows5_len, rows6_len, rows7_len, rows8_len, rows9_len, rows10_len, rows11_len, rows12_len, rows13_len, rows14_len, rows15_len, rows16_len, rows17_len]]
    exact rows18_valid
  exact checkCertRowsChunk_append 0 (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17) rows18 m17 h18_step

/-! ## 8. Soundness of the `𝔽₂` bitmask proof -/

/-- Parity of `∑_{i < n, m.testBit i} x i` in `𝔽₂`. -/
def xorRange (x : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => Bool.xor (xorRange x m n) (if m.testBit n then x n else false)

theorem xorRange_zero (x : Nat → Bool) : ∀ n, xorRange x 0 n = false
  | 0 => rfl
  | n + 1 => by simp [xorRange, xorRange_zero x n]

theorem xorRange_xor (x : Nat → Bool) (m₁ m₂ : Nat) :
    ∀ n, xorRange x (m₁ ^^^ m₂) n = Bool.xor (xorRange x m₁ n) (xorRange x m₂ n)
  | 0 => rfl
  | n + 1 => by
      simp only [xorRange, xorRange_xor x m₁ m₂ n]
      have ht : (m₁ ^^^ m₂).testBit n = Bool.xor (m₁.testBit n) (m₂.testBit n) :=
        Nat.testBit_xor m₁ m₂ n
      rw [ht]
      cases xorRange x m₁ n <;> cases xorRange x m₂ n <;>
        cases m₁.testBit n <;> cases m₂.testBit n <;> cases x n <;> rfl

private theorem testBit_one_eq (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k => simp [Nat.testBit_succ]

theorem xorRange_shiftLeft_one (x : Nat → Bool) (r : Nat) :
    ∀ n, xorRange x (1 <<< r) n = if r < n then x r else false
  | 0 => by simp [xorRange]
  | n + 1 => by
      have htb : (1 <<< r).testBit n = decide (n = r) := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq]
        by_cases h : r ≤ n
        · have h1 : decide (r ≤ n) = true := decide_eq_true h
          simp only [h1, Bool.true_and]
          by_cases he : n = r
          · subst he; simp
          · have hne : n - r ≠ 0 := by omega
            simp [hne, he]
        · have h1 : decide (r ≤ n) = false := decide_eq_false h
          have he : n ≠ r := by omega
          simp [h1, he]
      simp only [xorRange, xorRange_shiftLeft_one x r n, htb]
      by_cases hlt : r < n
      · have hne : n ≠ r := by omega
        have hlt1 : r < n + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases he : n = r
        · subst he; simp
        · have hlt1 : ¬ (r < n + 1) := by omega
          simp [hlt, he, hlt1]

theorem xorRange_tripleMask (x : Nat → Bool) (i j k : Nat)
    (hi : i < 171) (hj : j < 171) (hk : k < 171) :
    xorRange x (tripleMask (i, j, k)) 171 = Bool.xor (Bool.xor (x i) (x j)) (x k) := by
  simp only [tripleMask, xorRange_xor, xorRange_shiftLeft_one, hi, hj, hk, ite_true]

theorem combineRowAux_sound (x : Nat → Bool) :
    ∀ (mask : Nat) (bs : List Nat) (acc : Nat),
      (∀ b ∈ bs, xorRange x b 171 = false) →
      xorRange x acc 171 = false →
      xorRange x (combineRowAux mask bs acc) 171 = false
  | _, [], acc, _, hacc => hacc
  | 0, _ :: _, acc, _, hacc => hacc
  | mask + 1, b :: bs, acc, hbs, hacc => by
      simp only [combineRowAux]
      apply combineRowAux_sound x ((mask + 1) / 2) bs
      · intro b' hb'; exact hbs b' (List.mem_cons_of_mem b hb')
      · split
        · rw [xorRange_xor, hacc, hbs b (List.mem_cons_self ..)]; rfl
        · exact hacc

theorem checkCertRowsChunk_sound (x : Nat → Bool)
    (hbm : ∀ b ∈ tripleMasks, xorRange x b 171 = false) :
    ∀ (r : Nat) (rows : List Nat),
      r + rows.length = 171 →
      checkCertRowsChunk r rows = true →
      ∀ i, r ≤ i → i < 171 → x i = false
  | r, [], hlen, _, i, h1, h2 => by simp at hlen; omega
  | r, c :: cs, hlen, hok, i, h1, h2 => by
      simp only [checkCertRowsChunk, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrow, hrest⟩ := hok
      by_cases hi : i = r
      · subst hi
        have hz := combineRowAux_sound x c tripleMasks 0 hbm (xorRange_zero x 171)
        rw [← combineRowChunked_eq, hrow, xorRange_shiftLeft_one] at hz
        simp [h2] at hz
        exact hz
      · exact checkCertRowsChunk_sound x hbm (r + 1) cs (by simp at hlen; omega) hrest i (by omega) h2

/-- Every 2-torsion semicharacter vanishes on all `171` involutions of `PSL(2, 19)`. -/
theorem f_inv_zero {f : Mat2 → Bool} (hf : IsTwoTorsionSemichar f) :
    ∀ i, i < 171 → f (invOf i) = false := by
  let x : Nat → Bool := fun i => f (invOf i)
  have hbm : ∀ b ∈ tripleMasks, xorRange x b 171 = false := by
    intro b hb
    rw [tripleMasks_eq_map] at hb
    simp only [List.mem_map] at hb
    obtain ⟨⟨i, j, k⟩, ht, rfl⟩ := hb
    have hchk : checkTriple (i, j, k) = true := List.all_eq_true.mp all_triples_valid (i, j, k) ht
    simp only [checkTriple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, ha⟩, hb'⟩, _⟩, hcomm⟩, heq⟩ := hchk
    rw [xorRange_tripleMask x i j k hi hj hk]
    dsimp [x]
    have hsemi := hf (invOf i) (invOf j) ha hb' hcomm
    rw [heq] at hsemi
    rw [← hsemi]
    cases f (invOf k) <;> rfl
  intro i hi
  exact checkCertRowsChunk_sound x hbm 0 invMod2Rows (by rw [Nat.zero_add]; exact cert_len_rows) cert_CB_eq_I i (Nat.zero_le i) hi

/-! ## 9. Main theorems: `PSL(2, 19)` disproves Gil Alon's Conjecture -/

/-- **Main Theorem:** Every 2-torsion semicharacter on `PSL(2, 19)` is identically trivial.
    (By Cauchy's theorem, `2 ∤ |widehat(PSL(2, 19))|`, hence `3420 = |PSL(2, 19)| ∤ |widehat(PSL(2, 19))|`.) -/
theorem no_nontrivial_two_torsion_semichar :
    ∀ (f : Mat2 → Bool), IsTwoTorsionSemichar f →
      ∀ g : Mat2, isCanonSL2 g = true → f g = false := by
  intro f hf g hg
  have htr_lt : tr19 g < 19 := Nat.mod_lt _ (by omega)
  rcases trace_classification (tr19 g) htr_lt with h0 | h3 | h5 | h9 | h19 | ⟨h10, htr5⟩
  · have hidx := invIdx_lt hg h0
    have heq := invOf_invIdx hg h0
    rw [← heq]
    exact f_inv_zero hf (invIdx g) hidx
  · exact f_eq_false_of_odd_pow hf hg (by decide) (ppow_eq_one_of_polyPow hg h3)
  · exact f_eq_false_of_odd_pow hf hg (by decide) (ppow_eq_one_of_polyPow hg h5)
  · exact f_eq_false_of_odd_pow hf hg (by decide) (ppow_eq_one_of_polyPow hg h9)
  · exact f_eq_false_of_odd_pow hf hg (by decide) (ppow_eq_one_of_polyPow hg h19)
  · have hg5 : isCanonSL2 (ppow g 5) = true := isCanonSL2_ppow hg 5
    have htr5' : tr19 (ppow g 5) = 0 := tr19_ppow hg 5 htr5
    rw [f_eq_f_ppow5_of_pow10 hf hg (ppow_eq_one_of_polyPow hg h10)]
    have hidx := invIdx_lt hg5 htr5'
    have heq := invOf_invIdx hg5 htr5'
    rw [← heq]
    exact f_inv_zero hf (invIdx (ppow g 5)) hidx

/-- Multiplicative `{±1}`-valued form of a 2-torsion semicharacter `G → ℂ*`. -/
def IsPmOneSemichar (f : Mat2 → Int) : Prop :=
  (∀ g, isCanonSL2 g = true → f g = 1 ∨ f g = -1) ∧
  (∀ a b, isCanonSL2 a = true → isCanonSL2 b = true →
    pmul a b = pmul b a → f (pmul a b) = f a * f b)

/-- **Corollary (`{±1}`-valued form):** Every semicharacter `f : PSL(2, 19) → {±1}`
    satisfies `f g = 1` for all `g ∈ PSL(2, 19)`. -/
theorem no_nontrivial_pm1_semichar :
    ∀ (f : Mat2 → Int), IsPmOneSemichar f →
      ∀ g : Mat2, isCanonSL2 g = true → f g = 1 := by
  intro f ⟨hpm, hmul⟩ g hg
  let b : Mat2 → Bool := fun x => decide (f x = -1)
  have hb : IsTwoTorsionSemichar b := by
    intro x y hx hy hcomm
    have hx' := hpm x hx
    have hy' := hpm y hy
    have hxy := hmul x y hx hy hcomm
    dsimp [b]
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2 <;> simp [hxy, h1, h2]
  have hfalse : b g = false := no_nontrivial_two_torsion_semichar b hb g hg
  dsimp [b] at hfalse
  have hne : f g ≠ -1 := by simpa using hfalse
  rcases hpm g hg with h1 | h2
  · exact h1
  · exact absurd h2 hne

#print axioms card_PSL2_19
#print axioms nodup_allCanonSL2
#print axioms mem_allCanonSL2_iff
#print axioms no_nontrivial_two_torsion_semichar
#print axioms no_nontrivial_pm1_semichar

end AlonPSL2_19
