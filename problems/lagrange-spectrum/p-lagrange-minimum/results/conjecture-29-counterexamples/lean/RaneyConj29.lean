/-!
# Disproof Witness Certificates for Conjecture 29 of Dong–Dupont–O'Dorney–Waitkus

This standalone, zero-Mathlib Lean 4.37.1 file kernel-verifies our exact arithmetic
witness certificates for **Conjecture 29** (Section 8, p. 28) of:

  Brandon Dong, Soren Dupont, Evan M. O'Dorney, and W. Theo Waitkus,
  "Raney Transducers and the Lowest Point of the n-Lagrange Spectrum",
  *Integers* 25 (2025), Paper A47, DOI: 10.5281/zenodo.15536301
  (`arXiv:2409.15480v1`).

Conjecture 29 asserts that for each prime `p`:
1. The periodic part of the continued fraction of `ξ` attaining the minimal
   `λ_p(ξ) = max(λ(ξ), λ(pξ))` is unique up to reversal.
2. `λ(ξ) = λ(pξ) = α`.
3. The periodic parts of `ξ` and `pξ` are either equal or mutual reversals,
   depending only on `p`.

We verify explicit witness pairs `(M0, U, Q, V, W, cfV, cfW)` at two primes:
- **`p = 25357`**
- **`p = 27827`**

(A third prime counterexample, `p = 43613`, attains the exact same `(cfV, cfW)`
pair as `p = 27827`.)

## Honest Scope Statement

This Lean file kernel-verifies, with **no `sorry`, no `admit`, no custom axioms,
no `unsafe`, no `partial`, and no `native_decide`**:
- Textbook primality of `25357` and `27827` (via a proved-sound trial-division checker).
- General `2×2` integer matrix monoid, determinant, trace, and discriminant laws,
  including `det (lrMat w) = 1`, `det (cfMat cf) = (-1)^|cf|`, cyclic invariance of
  `trace` and `disc`, and the exact `lrMat ↔ cfMat` conjugation identities.
- Exact `SL₂(ℤ)` factorization `U * diag(p, 1) * Q = M0` with `det U = det Q = 1`
  and `det M0 = p`.
- Exact Raney transducer intertwining identity `M0 * lrMat V = lrMat W * M0`.
- Exact traces and discriminants of `lrMat V`, `lrMat W`, `cfMat cfV`, and `cfMat cfW`,
  plus the exact connection between `lrMat` (up to cyclic rotation and `J`-conjugation)
  and `cfMat`.
- Exact proof that the `suff[i] * pref[i]` denominator formula equals `(cfMat (rotate cf i)).c`
  for every cyclic index `i`.
- Exact computation of all cyclic denominators `C_i` and exact `minC` values across
  **all** cyclic rotations:
  - For `p = 25357`: `minC cfV = 955`, `minC cfW = 953`, `Δ = 9828221 = 13 * 241 * 3137`.
  - For `p = 27827`: `minC cfV = 7615 = 5 * 1523`, `minC cfW = 7625 = 5 * 1525`,
    `Δ = 534858125 = 5^4 * 37 * 101 * 229 = 25^2 * 855773`.
- Exact cross-multiplied squared Lagrange-number inequalities and ratios:
  - For `p = 25357`: `λ(V)^2 = 9828221 / 955^2 < 9828221 / 953^2 = λ(W)^2`
    (ratio `λ(W)^2 / λ(V)^2 = (955 / 953)^2`).
  - For `p = 27827`: `λ(W)^2 = 855773 / 305^2 = 21394325 / 1525^2 < 21394325 / 1523^2 = λ(V)^2`
    (ratio `λ(V)^2 / λ(W)^2 = (1525 / 1523)^2`).
- Exact proof that `cfV` and `cfW` are **not** cyclic shifts of each other and **not**
  cyclic shifts of each other's reversal (`¬ EquivUpToRev cfV cfW`).

**What is outside this file:** This file verifies the arithmetic certificates for
`p = 25357` and `p = 27827`. It does **not** define the Lagrange number `λ(ξ)`,
state Conjecture 29, prove global minimality (`min L_p = λ_p(ξ)`), prove the
isolation bound `β`, or cover the third prime `p = 43613`. Global minimality and
the exhaustion of all surviving cycles (for `25357`, `27827`, and `43613`) are
carried out by the exact, zero-float Algorithm 21 verifier `check.py` (which ships
alongside this file), so the disproof depends on both `check.py` and the
arithmetic certificates verified here.
-/

namespace RaneyConj29

/-! ## 1. Exact `2×2` Integer Matrices -/

/-- A `2×2` integer matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2

/-- Identity matrix `I = [[1, 0], [0, 1]]`. -/
def id : Mat2 := ⟨1, 0, 0, 1⟩

/-- Standard `2×2` matrix multiplication. -/
def mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c,
   x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c,
   x.c * y.b + x.d * y.d⟩

instance : One Mat2 := ⟨Mat2.id⟩
instance : Mul Mat2 := ⟨Mat2.mul⟩

theorem one_def : (1 : Mat2) = ⟨1, 0, 0, 1⟩ := rfl
theorem mul_def (x y : Mat2) : x * y = mul x y := rfl

/-- Determinant `a*d - b*c`. -/
def det (m : Mat2) : Int := m.a * m.d - m.b * m.c

/-- Trace `a + d`. -/
def trace (m : Mat2) : Int := m.a + m.d

/-- Quadratic discriminant `tr(M)^2 - 4 det(M)`. -/
def disc (m : Mat2) : Int := m.trace * m.trace - 4 * m.det

/-- Raney `L` generator `[[1, 0], [1, 1]]` (represented by `false`). -/
def Lmat : Mat2 := ⟨1, 0, 1, 1⟩

/-- Raney `R` generator `[[1, 1], [0, 1]]` (represented by `true`). -/
def Rmat : Mat2 := ⟨1, 1, 0, 1⟩

/-- Involution `J = [[0, 1], [1, 0]]` exchanging `L` and `R` under conjugation. -/
def Jmat : Mat2 := ⟨0, 1, 1, 0⟩

/-- Continued-fraction step matrix `B(b) = [[b, 1], [1, 0]]`. -/
def Bmat (b : Nat) : Mat2 := ⟨(b : Int), 1, 1, 0⟩

/-- Diagonal scaling matrix `diag(p, 1) = [[p, 0], [0, 1]]`. -/
def diagP (p : Int) : Mat2 := ⟨p, 0, 0, 1⟩

/-- Product of `L`/`R` generator matrices (`false = L`, `true = R`). -/
def lrMat : List Bool → Mat2
  | [] => 1
  | false :: ws => Lmat * lrMat ws
  | true :: ws => Rmat * lrMat ws

/-- Product of continued-fraction step matrices `∏ [[b, 1], [1, 0]]`. -/
def cfMat : List Nat → Mat2
  | [] => 1
  | b :: bs => Bmat b * cfMat bs

/-! ## 2. General Monoid, Determinant, Trace, and Conjugation Laws -/

theorem one_mul (x : Mat2) : 1 * x = x := by
  cases x
  simp [one_def, mul_def, mul]

theorem mul_one (x : Mat2) : x * 1 = x := by
  cases x
  simp [one_def, mul_def, mul]

theorem mul_assoc (x y z : Mat2) : (x * y) * z = x * (y * z) := by
  cases x; cases y; cases z
  simp only [mul_def, mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
  · simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
  · simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
  · simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]

theorem det_one : det 1 = 1 := by decide

theorem det_Lmat : det Lmat = 1 := by decide

theorem det_Rmat : det Rmat = 1 := by decide

theorem det_Jmat : det Jmat = -1 := by decide

theorem det_Bmat (b : Nat) : det (Bmat b) = -1 := by
  simp [det, Bmat]

theorem det_diagP (p : Int) : det (diagP p) = p := by
  simp [det, diagP]

theorem det_mul (x y : Mat2) : det (x * y) = det x * det y := by
  cases x with | mk xa xb xc xd =>
  cases y with | mk ya yb yc yd =>
  simp only [det, mul_def, mul]
  grind

theorem trace_mul_comm (x y : Mat2) : trace (x * y) = trace (y * x) := by
  cases x with | mk xa xb xc xd =>
  cases y with | mk ya yb yc yd =>
  simp only [trace, mul_def, mul]
  simp only [Int.mul_comm ya xa, Int.mul_comm yc xb, Int.mul_comm yb xc, Int.mul_comm yd xd]
  omega

theorem disc_mul_comm (x y : Mat2) : disc (x * y) = disc (y * x) := by
  simp only [disc, trace_mul_comm x y, det_mul x y, det_mul y x, Int.mul_comm (det x) (det y)]

theorem lrMat_append (xs ys : List Bool) : lrMat (xs ++ ys) = lrMat xs * lrMat ys := by
  induction xs with
  | nil => simp [lrMat, one_mul]
  | cons b bs ih =>
    cases b <;> simp [lrMat, ih, mul_assoc]

theorem det_lrMat (w : List Bool) : det (lrMat w) = 1 := by
  induction w with
  | nil => simp [lrMat, det_one]
  | cons b bs ih =>
    cases b <;> simp [lrMat, det_mul, det_Lmat, det_Rmat, ih]

theorem cfMat_append (xs ys : List Nat) : cfMat (xs ++ ys) = cfMat xs * cfMat ys := by
  induction xs with
  | nil => simp [cfMat, one_mul]
  | cons b bs ih => simp [cfMat, ih, mul_assoc]

theorem det_cfMat (cf : List Nat) : det (cfMat cf) = (-1 : Int) ^ cf.length := by
  induction cf with
  | nil => simp [cfMat, det_one]
  | cons b bs ih =>
    simp [cfMat, det_mul, det_Bmat, ih, Int.pow_succ, Int.mul_comm]

theorem Jmat_sq : Jmat * Jmat = 1 := by decide

theorem Jmat_mul_Bmat (b : Nat) : Jmat * Bmat b = ⟨1, 0, (b : Int), 1⟩ := by
  simp [Jmat, Bmat, mul_def, mul]

theorem Bmat_mul_Jmat (b : Nat) : Bmat b * Jmat = ⟨1, (b : Int), 0, 1⟩ := by
  simp [Jmat, Bmat, mul_def, mul]

theorem lrMat_replicate_L (n : Nat) : lrMat (List.replicate n false) = ⟨1, 0, (n : Int), 1⟩ := by
  induction n with
  | zero => simp [lrMat, one_def]
  | succ k ih =>
    simp only [List.replicate_succ, lrMat, ih, mul_def, mul, Lmat, Mat2.mk.injEq]
    omega

theorem lrMat_replicate_R (n : Nat) : lrMat (List.replicate n true) = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => simp [lrMat, one_def]
  | succ k ih =>
    simp only [List.replicate_succ, lrMat, ih, mul_def, mul, Rmat, Mat2.mk.injEq]
    omega

/-- Linear-time tail-recursive evaluator for `M * lrMat w` (avoids kernel projection blow-up). -/
def lrMatAcc (w : List Bool) (a b c d : Int) : Mat2 :=
  match w with
  | [] => ⟨a, b, c, d⟩
  | false :: ws => lrMatAcc ws (a + b) b (c + d) d
  | true :: ws => lrMatAcc ws a (a + b) c (c + d)

theorem mul_lrMat_eq_acc (a b c d : Int) (w : List Bool) :
    (⟨a, b, c, d⟩ : Mat2) * lrMat w = lrMatAcc w a b c d := by
  induction w generalizing a b c d with
  | nil => simp [lrMat, lrMatAcc, mul_one]
  | cons ch ws ih =>
    cases ch
    · simp only [lrMat, lrMatAcc, ← mul_assoc]
      have hL : (⟨a, b, c, d⟩ : Mat2) * Lmat = ⟨a + b, b, c + d, d⟩ := by
        simp [mul_def, mul, Lmat]
      rw [hL, ih]
    · simp only [lrMat, lrMatAcc, ← mul_assoc]
      have hR : (⟨a, b, c, d⟩ : Mat2) * Rmat = ⟨a, a + b, c, c + d⟩ := by
        simp [mul_def, mul, Rmat]
      rw [hR, ih]

theorem lrMat_eq_acc (w : List Bool) : lrMat w = lrMatAcc w 1 0 0 1 := by
  rw [← one_mul (lrMat w), one_def, mul_lrMat_eq_acc]

/-- Linear-time tail-recursive evaluator for `M * cfMat cf` (avoids kernel projection blow-up). -/
def cfMatAcc (cf : List Nat) (a b c d : Int) : Mat2 :=
  match cf with
  | [] => ⟨a, b, c, d⟩
  | k :: ks => cfMatAcc ks (a * (k : Int) + b) a (c * (k : Int) + d) c

theorem mul_cfMat_eq_acc (a b c d : Int) (cf : List Nat) :
    (⟨a, b, c, d⟩ : Mat2) * cfMat cf = cfMatAcc cf a b c d := by
  induction cf generalizing a b c d with
  | nil => simp [cfMat, cfMatAcc, mul_one]
  | cons k ks ih =>
    simp only [cfMat, cfMatAcc, ← mul_assoc]
    have hB : (⟨a, b, c, d⟩ : Mat2) * Bmat k = ⟨a * (k : Int) + b, a, c * (k : Int) + d, c⟩ := by
      simp [mul_def, mul, Bmat]
    rw [hB, ih]

theorem cfMat_eq_acc (cf : List Nat) : cfMat cf = cfMatAcc cf 1 0 0 1 := by
  rw [← one_mul (cfMat cf), one_def, mul_cfMat_eq_acc]

theorem lrMat_pair_LR (a b : Nat) :
    lrMat (List.replicate a false ++ List.replicate b true) =
      Jmat * (Bmat a * Bmat b) * Jmat := by
  rw [lrMat_append, lrMat_replicate_L, lrMat_replicate_R,
      ← Jmat_mul_Bmat a, ← Bmat_mul_Jmat b]
  simp only [mul_assoc]

theorem lrMat_pair_RL (a b : Nat) :
    lrMat (List.replicate a true ++ List.replicate b false) = Bmat a * Bmat b := by
  rw [lrMat_append, lrMat_replicate_R, lrMat_replicate_L,
      ← Bmat_mul_Jmat a, ← Jmat_mul_Bmat b]
  calc (Bmat a * Jmat) * (Jmat * Bmat b)
      = Bmat a * (Jmat * (Jmat * Bmat b)) := by rw [mul_assoc]
    _ = Bmat a * ((Jmat * Jmat) * Bmat b) := by rw [← mul_assoc Jmat Jmat]
    _ = Bmat a * (1 * Bmat b) := by rw [Jmat_sq]
    _ = Bmat a * Bmat b := by rw [one_mul]

/-- Cyclic rotation of a list left by `i` positions. -/
def rotate {α : Type} (xs : List α) (i : Nat) : List α :=
  xs.drop i ++ xs.take i

theorem cfMat_rotate_eq (cf : List Nat) (i : Nat) :
    cfMat (rotate cf i) = cfMat (cf.drop i) * cfMat (cf.take i) := by
  simp [rotate, cfMat_append]

/-- The denominator `C_i` computed from `suff = cfMat (cf.drop i)` and `pref = cfMat (cf.take i)`
equals `(cfMat (rotate cf i)).c` identically. -/
theorem c_rotate_eq_suff_pref (cf : List Nat) (i : Nat) :
    (cfMat (rotate cf i)).c =
      (cfMat (cf.drop i)).c * (cfMat (cf.take i)).a +
      (cfMat (cf.drop i)).d * (cfMat (cf.take i)).c := by
  rw [cfMat_rotate_eq]
  rfl

theorem trace_cfMat_rotate (cf : List Nat) (i : Nat) :
    trace (cfMat (rotate cf i)) = trace (cfMat cf) := by
  rw [cfMat_rotate_eq, trace_mul_comm, ← cfMat_append, List.take_append_drop]

theorem det_cfMat_rotate (cf : List Nat) (i : Nat) :
    det (cfMat (rotate cf i)) = det (cfMat cf) := by
  rw [cfMat_rotate_eq, det_mul, Int.mul_comm, ← det_mul, ← cfMat_append, List.take_append_drop]

theorem disc_cfMat_rotate (cf : List Nat) (i : Nat) :
    disc (cfMat (rotate cf i)) = disc (cfMat cf) := by
  simp [disc, trace_cfMat_rotate, det_cfMat_rotate]

end Mat2

/-! ## 3. Helpers: LR Word Parsing, Run-Length Coding, Cyclic Equivalence, and Primality -/

/-- Parse an `'L'`/`'R'` string into `List Bool` (`false = L`, `true = R`). -/
def parseLR (s : String) : List Bool :=
  s.toList.map (fun c => c == 'R')

/-- Group consecutive equal symbols into run lengths. -/
private def runsAux : Bool → Nat → List Bool → List Nat
  | _, k, [] => [k]
  | cur, k, b :: bs =>
    if b == cur then runsAux cur (k + 1) bs
    else k :: runsAux b 1 bs

/-- Cyclic run-length sequence matching `check.py`'s `lr_to_runs`
plus wrap-around merge when the first and last letters coincide. -/
def lrCyclicRuns : List Bool → List Nat
  | [] => []
  | b :: bs =>
    let rs := runsAux b 1 bs
    match rs with
    | [] => []
    | [r] => [r]
    | r0 :: rest =>
      if b == bs.getLastD b then
        match rest.reverse with
        | [] => [r0]
        | rLast :: midRev => (r0 + rLast) :: midRev.reverse
      else
        r0 :: rest

/-- All `|xs|` cyclic rotations of `xs`. -/
def allRotations {α : Type} (xs : List α) : List (List α) :=
  (List.range xs.length).map (Mat2.rotate xs)

/-- List of all cyclic denominators `C_i = (cfMat (rotate cf i)).c` for `0 ≤ i < |cf|`. -/
def cfCList (cf : List Nat) : List Int :=
  (allRotations cf).map (fun r => (Mat2.cfMat r).c)

/-- Fast equivalent of `cfCList` using the linear-time accumulator `cfMatAcc`. -/
def cfCListFast (cf : List Nat) : List Int :=
  (allRotations cf).map (fun r => (Mat2.cfMatAcc r 1 0 0 1).c)

theorem cfCList_eq_fast (cf : List Nat) : cfCList cf = cfCListFast cf := by
  simp [cfCList, cfCListFast, Mat2.cfMat_eq_acc]

/-- Minimum denominator over all cyclic rotations of `cf` (returns `0` on empty list). -/
def minC (cf : List Nat) : Int :=
  match cfCList cf with
  | [] => 0
  | x :: xs => xs.foldl min x

/-- Equivalence of periodic continued fractions up to cyclic shift and reversal. -/
def EquivUpToRev (xs ys : List Nat) : Prop :=
  (∃ i < xs.length, Mat2.rotate xs i = ys) ∨
  (∃ i < xs.length, Mat2.rotate xs.reverse i = ys)

instance (xs ys : List Nat) : Decidable (EquivUpToRev xs ys) := by
  unfold EquivUpToRev
  infer_instance

/-- Textbook definition of primality over `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Fuel-bounded odd trial division starting at `d`. -/
def noOddDivisor (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noOddDivisor n (d + 2) fuel

/-- Decidable primality check using trial division by `2` and odd integers `d ≥ 3`. -/
def isPrimeBool (n : Nat) (fuel : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noOddDivisor n 3 fuel

private theorem noOddDivisor_sound (n d fuel : Nat)
    (hodd : d % 2 = 1)
    (hfuel : (d + 2 * fuel) * (d + 2 * fuel) > n)
    (hcheck : noOddDivisor n d fuel = true) :
    ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk _ hk2
    have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    simp at hfuel
    omega
  | succ f ih =>
    unfold noOddDivisor at hcheck
    by_cases hgt : d * d > n
    · intro k hdk _ hk2
      have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hcheck
      by_cases hmod : n % d = 0
      · simp [hmod] at hcheck
      · simp [hmod] at hcheck
        have hstep : ((d + 2) + 2 * f) * ((d + 2) + 2 * f) > n := by
          have heq : (d + 2) + 2 * f = d + 2 * (f + 1) := by omega
          rw [heq]; exact hfuel
        have hodd' : (d + 2) % 2 = 1 := by omega
        intro k hdk hkodd hk2 hdiv
        by_cases heq : k = d
        · subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
        · have hge : d + 2 ≤ k := by omega
          exact ih (d + 2) hodd' hstep hcheck k hge hkodd hk2 hdiv

theorem isPrimeBool_sound (n fuel : Nat)
    (hfuel : (3 + 2 * fuel) * (3 + 2 * fuel) > n)
    (h : isPrimeBool n fuel = true) : IsPrime n := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    have hge2 : 2 ≤ n := by omega
    by_cases heq2 : n = 2
    · subst heq2
      refine ⟨by omega, ?_⟩
      intro d hd
      have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
      have hpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      omega
    · have hne2 : (n == 2) = false := by simp [heq2]
      simp only [hne2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmod2 : n % 2 = 0
      · simp [hmod2] at h
      · have hmod2b : (n % 2 == 0) = false := by simp [hmod2]
        simp only [hmod2b, Bool.false_eq_true, ↓reduceIte] at h
        have hnoOdd := noOddDivisor_sound n 3 fuel (by omega) hfuel h
        refine ⟨hge2, ?_⟩
        intro d hd
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hn : d = n
          · exact Or.inr hn
          · exfalso
            obtain ⟨q, hq⟩ := hd
            have hqpos : 1 ≤ q := by
              by_cases h0 : q = 0
              · subst h0; simp at hq; omega
              · omega
            have hqge2 : 2 ≤ q := by
              by_cases hq1 : q = 1
              · subst hq1; simp at hq; exact absurd hq.symm hn
              · omega
            have hmin_div : (min d q) ∣ n := by
              by_cases hle : d ≤ q
              · rw [Nat.min_eq_left hle]; exact ⟨q, hq⟩
              · rw [Nat.min_eq_right (by omega)]; exact ⟨d, by rw [Nat.mul_comm]; exact hq⟩
            have hmin_sq : min d q * min d q ≤ n := by
              rw [hq]
              by_cases hle : d ≤ q
              · rw [Nat.min_eq_left hle]; exact Nat.mul_le_mul_left d hle
              · rw [Nat.min_eq_right (by omega)]
                calc q * q ≤ q * d := Nat.mul_le_mul_left q (by omega)
                  _ = d * q := Nat.mul_comm q d
            have hmin_ge2 : 2 ≤ min d q := by
              by_cases hle : d ≤ q
              · rw [Nat.min_eq_left hle]; omega
              · rw [Nat.min_eq_right (by omega)]; omega
            have hmin_odd : min d q % 2 = 1 := by
              by_cases he : min d q % 2 = 0
              · exfalso
                have h2dvd : 2 ∣ min d q := Nat.dvd_of_mod_eq_zero he
                have h2n : 2 ∣ n := Nat.dvd_trans h2dvd hmin_div
                exact hmod2 (Nat.mod_eq_zero_of_dvd h2n)
              · omega
            have hmin_ge3 : 3 ≤ min d q := by omega
            exact hnoOdd (min d q) hmin_ge3 hmin_odd hmin_sq hmin_div

/-! ## 4. Witness Certificate at `p = 25357` -/

namespace P25357

def p : Int := 25357
def M0 : Mat2 := ⟨117, 115, 101, 316⟩
def U : Mat2 := ⟨-22, 117, -19, 101⟩
def Q : Mat2 := ⟨0, -1, 1, -4767⟩

def V_str : String := "RLRLLRLLRRLRLLRRLR"
def W_str : String := "LRLRRLLRLRRLRRLLRL"

def V : List Bool := parseLR V_str
def W : List Bool := parseLR W_str

def cfV : List Nat := [1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2]
def cfW : List Nat := [1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2]

theorem prime_25357 : IsPrime 25357 :=
  isPrimeBool_sound 25357 80 (by decide) (by decide)

theorem det_M0 : Mat2.det M0 = 25357 := by decide
theorem det_U : Mat2.det U = 1 := by decide
theorem det_Q : Mat2.det Q = 1 := by decide
theorem factor_M0 : U * Mat2.diagP p * Q = M0 := by decide

private theorem lrV_val : Mat2.lrMat V = ⟨1507, 2569, 955, 1628⟩ := by
  rw [Mat2.lrMat_eq_acc]; decide

private theorem lrW_val : Mat2.lrMat W = ⟨1623, 953, 2575, 1512⟩ := by
  rw [Mat2.lrMat_eq_acc]; decide

private theorem cfV_val : Mat2.cfMat cfV = ⟨2583, 955, 1493, 552⟩ := by
  rw [Mat2.cfMat_eq_acc]; decide

private theorem cfW_val : Mat2.cfMat cfW = ⟨2576, 953, 1511, 559⟩ := by
  rw [Mat2.cfMat_eq_acc]; decide

theorem intertwine : M0 * Mat2.lrMat V = Mat2.lrMat W * M0 := by
  rw [lrV_val, lrW_val]; decide

theorem trace_lrV : Mat2.trace (Mat2.lrMat V) = 3135 := by rw [lrV_val]; decide
theorem trace_lrW : Mat2.trace (Mat2.lrMat W) = 3135 := by rw [lrW_val]; decide
theorem det_lrV : Mat2.det (Mat2.lrMat V) = 1 := Mat2.det_lrMat V
theorem det_lrW : Mat2.det (Mat2.lrMat W) = 1 := Mat2.det_lrMat W
theorem disc_lrV : Mat2.disc (Mat2.lrMat V) = 9828221 := by rw [lrV_val]; decide
theorem disc_lrW : Mat2.disc (Mat2.lrMat W) = 9828221 := by rw [lrW_val]; decide

theorem trace_cfV : Mat2.trace (Mat2.cfMat cfV) = 3135 := by rw [cfV_val]; decide
theorem trace_cfW : Mat2.trace (Mat2.cfMat cfW) = 3135 := by rw [cfW_val]; decide
theorem det_cfV : Mat2.det (Mat2.cfMat cfV) = 1 := by rw [cfV_val]; decide
theorem det_cfW : Mat2.det (Mat2.cfMat cfW) = 1 := by rw [cfW_val]; decide
theorem disc_cfV : Mat2.disc (Mat2.cfMat cfV) = 9828221 := by rw [cfV_val]; decide
theorem disc_cfW : Mat2.disc (Mat2.cfMat cfW) = 9828221 := by rw [cfW_val]; decide
theorem disc_factor : (9828221 : Int) = 13 * 241 * 3137 := by decide

theorem runs_V_eq_cfV : Mat2.rotate (lrCyclicRuns V) 1 = cfV := by decide
theorem runs_W_eq_cfW : Mat2.rotate (lrCyclicRuns W) 1 = cfW := by decide

theorem lrMat_V_rot_eq_J_cfV_J :
    Mat2.lrMat (Mat2.rotate V 1) = Mat2.Jmat * Mat2.cfMat cfV * Mat2.Jmat := by
  rw [Mat2.lrMat_eq_acc, cfV_val]; decide

theorem lrMat_W_rot_eq_cfW :
    Mat2.lrMat (Mat2.rotate W 1) = Mat2.cfMat cfW := by
  rw [Mat2.lrMat_eq_acc, cfW_val]; decide

theorem cfCList_V :
    cfCList cfV = [1493, 1493, 955, 1735, 1009, 1061, 1475, 1475, 1061, 1009, 1735, 955] := by
  rw [cfCList_eq_fast]; decide

theorem cfCList_W :
    cfCList cfW = [1511, 1459, 1057, 1057, 1459, 1511, 953, 1733, 1015, 1015, 1733, 953] := by
  rw [cfCList_eq_fast]; decide

theorem minC_V : minC cfV = 955 := by simp [minC, cfCList_V]; decide
theorem minC_W : minC cfW = 953 := by simp [minC, cfCList_W]; decide

theorem minC_V_spec :
    (∀ i < cfV.length, 955 ≤ (Mat2.cfMat (Mat2.rotate cfV i)).c) ∧
    (Mat2.cfMat (Mat2.rotate cfV 2)).c = 955 ∧
    (Mat2.cfMat (Mat2.rotate cfV 11)).c = 955 := by
  simp only [Mat2.cfMat_eq_acc]; decide

theorem minC_W_spec :
    (∀ i < cfW.length, 953 ≤ (Mat2.cfMat (Mat2.rotate cfW i)).c) ∧
    (Mat2.cfMat (Mat2.rotate cfW 6)).c = 953 ∧
    (Mat2.cfMat (Mat2.rotate cfW 11)).c = 953 := by
  simp only [Mat2.cfMat_eq_acc]; decide

/-- Exact cross-multiplied inequality proving `λ(V)^2 = 9828221 / 955^2 < 9828221 / 953^2 = λ(W)^2`. -/
theorem lagrange_sq_V_lt_W :
    Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2 <
    Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2 := by
  rw [disc_cfV, disc_cfW, minC_V, minC_W]; decide

/-- Exact cross-multiplied ratio identity `λ(W)^2 / λ(V)^2 = (955 / 953)^2`. -/
theorem lagrange_sq_ratio :
    (Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2) * 953 ^ 2 =
    (Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2) * 955 ^ 2 := by
  rw [disc_cfV, disc_cfW, minC_V, minC_W]; decide

theorem not_equiv_up_to_rev : ¬ EquivUpToRev cfV cfW := by decide

/-- Summary certificate bundling all verified facts for `p = 25357`. -/
theorem certificate_25357 :
    IsPrime 25357 ∧
    Mat2.det M0 = 25357 ∧ Mat2.det U = 1 ∧ Mat2.det Q = 1 ∧
    U * Mat2.diagP p * Q = M0 ∧
    M0 * Mat2.lrMat V = Mat2.lrMat W * M0 ∧
    Mat2.trace (Mat2.lrMat V) = 3135 ∧ Mat2.trace (Mat2.lrMat W) = 3135 ∧
    Mat2.disc (Mat2.cfMat cfV) = 9828221 ∧ Mat2.disc (Mat2.cfMat cfW) = 9828221 ∧
    minC cfV = 955 ∧ minC cfW = 953 ∧
    Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2 < Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2 ∧
    ¬ EquivUpToRev cfV cfW :=
  ⟨prime_25357, det_M0, det_U, det_Q, factor_M0, intertwine,
   trace_lrV, trace_lrW, disc_cfV, disc_cfW, minC_V, minC_W,
   lagrange_sq_V_lt_W, not_equiv_up_to_rev⟩

end P25357

/-! ## 5. Witness Certificate at `p = 27827` -/

namespace P27827

def p : Int := 27827
def M0 : Mat2 := ⟨111, 106, 82, 329⟩
def U : Mat2 := ⟨-23, 111, -17, 82⟩
def Q : Mat2 := ⟨0, -1, 1, -5765⟩

def V_str : String := "LLRRLRLRLLRRLLRLRLRLRR"
def W_str : String := "LLRRLRLRLRRLLRRLLRLRLR"

def V : List Bool := parseLR V_str
def W : List Bool := parseLR W_str

def cfV : List Nat := [2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2]
def cfW : List Nat := [2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1]

theorem prime_27827 : IsPrime 27827 :=
  isPrimeBool_sound 27827 84 (by decide) (by decide)

theorem det_M0 : Mat2.det M0 = 27827 := by decide
theorem det_U : Mat2.det U = 1 := by decide
theorem det_Q : Mat2.det Q = 1 := by decide
theorem factor_M0 : U * Mat2.diagP p * Q = M0 := by decide

private theorem lrV_val : Mat2.lrMat V = ⟨3196, 8365, 7615, 19931⟩ := by
  rw [Mat2.lrMat_eq_acc]; decide

private theorem lrW_val : Mat2.lrMat W = ⟨4776, 7705, 11375, 18351⟩ := by
  rw [Mat2.lrMat_eq_acc]; decide

private theorem cfV_val : Mat2.cfMat cfV = ⟨19931, 7615, 8365, 3196⟩ := by
  rw [Mat2.cfMat_eq_acc]; decide

private theorem cfW_val : Mat2.cfMat cfW = ⟨18351, 11375, 7705, 4776⟩ := by
  rw [Mat2.cfMat_eq_acc]; decide

theorem intertwine : M0 * Mat2.lrMat V = Mat2.lrMat W * M0 := by
  rw [lrV_val, lrW_val]; decide

theorem trace_lrV : Mat2.trace (Mat2.lrMat V) = 23127 := by rw [lrV_val]; decide
theorem trace_lrW : Mat2.trace (Mat2.lrMat W) = 23127 := by rw [lrW_val]; decide
theorem det_lrV : Mat2.det (Mat2.lrMat V) = 1 := Mat2.det_lrMat V
theorem det_lrW : Mat2.det (Mat2.lrMat W) = 1 := Mat2.det_lrMat W
theorem disc_lrV : Mat2.disc (Mat2.lrMat V) = 534858125 := by rw [lrV_val]; decide
theorem disc_lrW : Mat2.disc (Mat2.lrMat W) = 534858125 := by rw [lrW_val]; decide

theorem trace_cfV : Mat2.trace (Mat2.cfMat cfV) = 23127 := by rw [cfV_val]; decide
theorem trace_cfW : Mat2.trace (Mat2.cfMat cfW) = 23127 := by rw [cfW_val]; decide
theorem det_cfV : Mat2.det (Mat2.cfMat cfV) = 1 := by rw [cfV_val]; decide
theorem det_cfW : Mat2.det (Mat2.cfMat cfW) = 1 := by rw [cfW_val]; decide
theorem disc_cfV : Mat2.disc (Mat2.cfMat cfV) = 534858125 := by rw [cfV_val]; decide
theorem disc_cfW : Mat2.disc (Mat2.cfMat cfW) = 534858125 := by rw [cfW_val]; decide
theorem disc_factor : (534858125 : Int) = 5 ^ 4 * 37 * 101 * 229 := by decide
theorem disc_factor_25sq : (534858125 : Int) = 25 ^ 2 * 855773 := by decide

theorem runs_V_eq_cfV : lrCyclicRuns V = cfV := by decide
theorem runs_W_eq_cfW : lrCyclicRuns W = cfW := by decide

theorem lrMat_V_eq_J_cfV_J :
    Mat2.lrMat V = Mat2.Jmat * Mat2.cfMat cfV * Mat2.Jmat := by
  rw [lrV_val, cfV_val]; decide

theorem lrMat_W_eq_J_cfW_J :
    Mat2.lrMat W = Mat2.Jmat * Mat2.cfMat cfW * Mat2.Jmat := by
  rw [lrW_val, cfW_val]; decide

theorem cfCList_V :
    cfCList cfV = [8365, 7625, 11315, 10085, 10085, 11315, 7625, 8365,
                   7615, 11375, 9965, 10435, 10435, 9965, 11375, 7615] := by
  rw [cfCList_eq_fast]; decide

theorem cfCList_W :
    cfCList cfW = [7705, 7705, 11375, 9905, 10645, 9895, 11405, 7625,
                   8255, 8255, 7625, 11405, 9895, 10645, 9905, 11375] := by
  rw [cfCList_eq_fast]; decide

theorem minC_V : minC cfV = 7615 := by simp [minC, cfCList_V]; decide
theorem minC_W : minC cfW = 7625 := by simp [minC, cfCList_W]; decide
theorem minC_V_factor : minC cfV = 5 * 1523 := by rw [minC_V]; decide
theorem minC_W_factor : minC cfW = 5 * 1525 := by rw [minC_W]; decide

theorem minC_V_spec :
    (∀ i < cfV.length, 7615 ≤ (Mat2.cfMat (Mat2.rotate cfV i)).c) ∧
    (Mat2.cfMat (Mat2.rotate cfV 8)).c = 7615 ∧
    (Mat2.cfMat (Mat2.rotate cfV 15)).c = 7615 := by
  simp only [Mat2.cfMat_eq_acc]; decide

theorem minC_W_spec :
    (∀ i < cfW.length, 7625 ≤ (Mat2.cfMat (Mat2.rotate cfW i)).c) ∧
    (Mat2.cfMat (Mat2.rotate cfW 7)).c = 7625 ∧
    (Mat2.cfMat (Mat2.rotate cfW 10)).c = 7625 := by
  simp only [Mat2.cfMat_eq_acc]; decide

/-- Exact reduced forms of `λ(V)^2` and `λ(W)^2` after canceling `5^2 = 25` (and `5^4 = 625` for `W`). -/
theorem lagrange_sq_V_reduced :
    Mat2.disc (Mat2.cfMat cfV) * 1523 ^ 2 = 21394325 * (minC cfV) ^ 2 := by
  rw [disc_cfV, minC_V]; decide

theorem lagrange_sq_W_reduced :
    Mat2.disc (Mat2.cfMat cfW) * 1525 ^ 2 = 21394325 * (minC cfW) ^ 2 := by
  rw [disc_cfW, minC_W]; decide

theorem lagrange_sq_W_reduced_lowest :
    Mat2.disc (Mat2.cfMat cfW) * 305 ^ 2 = 855773 * (minC cfW) ^ 2 := by
  rw [disc_cfW, minC_W]; decide

/-- Exact cross-multiplied inequality proving `λ(W)^2 = 855773 / 305^2 < 21394325 / 1523^2 = λ(V)^2`. -/
theorem lagrange_sq_W_lt_V :
    Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2 <
    Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2 := by
  rw [disc_cfV, disc_cfW, minC_V, minC_W]; decide

/-- Exact cross-multiplied ratio identity `λ(V)^2 / λ(W)^2 = (1525 / 1523)^2`. -/
theorem lagrange_sq_ratio :
    (Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2) * 1523 ^ 2 =
    (Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2) * 1525 ^ 2 := by
  rw [disc_cfV, disc_cfW, minC_V, minC_W]; decide

theorem not_equiv_up_to_rev : ¬ EquivUpToRev cfV cfW := by decide

/-- Summary certificate bundling all verified facts for `p = 27827`. -/
theorem certificate_27827 :
    IsPrime 27827 ∧
    Mat2.det M0 = 27827 ∧ Mat2.det U = 1 ∧ Mat2.det Q = 1 ∧
    U * Mat2.diagP p * Q = M0 ∧
    M0 * Mat2.lrMat V = Mat2.lrMat W * M0 ∧
    Mat2.trace (Mat2.lrMat V) = 23127 ∧ Mat2.trace (Mat2.lrMat W) = 23127 ∧
    Mat2.disc (Mat2.cfMat cfV) = 534858125 ∧ Mat2.disc (Mat2.cfMat cfW) = 534858125 ∧
    minC cfV = 7615 ∧ minC cfW = 7625 ∧
    Mat2.disc (Mat2.cfMat cfW) * (minC cfV) ^ 2 < Mat2.disc (Mat2.cfMat cfV) * (minC cfW) ^ 2 ∧
    ¬ EquivUpToRev cfV cfW :=
  ⟨prime_27827, det_M0, det_U, det_Q, factor_M0, intertwine,
   trace_lrV, trace_lrW, disc_cfV, disc_cfW, minC_V, minC_W,
   lagrange_sq_W_lt_V, not_equiv_up_to_rev⟩

end P27827

end RaneyConj29

/-! ## 6. Axiom Audit -/

#print axioms RaneyConj29.Mat2.mul_assoc
#print axioms RaneyConj29.Mat2.det_mul
#print axioms RaneyConj29.Mat2.det_lrMat
#print axioms RaneyConj29.Mat2.det_cfMat
#print axioms RaneyConj29.Mat2.c_rotate_eq_suff_pref
#print axioms RaneyConj29.Mat2.disc_cfMat_rotate
#print axioms RaneyConj29.isPrimeBool_sound
#print axioms RaneyConj29.P25357.prime_25357
#print axioms RaneyConj29.P25357.certificate_25357
#print axioms RaneyConj29.P25357.lagrange_sq_V_lt_W
#print axioms RaneyConj29.P25357.lagrange_sq_ratio
#print axioms RaneyConj29.P25357.not_equiv_up_to_rev
#print axioms RaneyConj29.P27827.prime_27827
#print axioms RaneyConj29.P27827.certificate_27827
#print axioms RaneyConj29.P27827.lagrange_sq_W_lt_V
#print axioms RaneyConj29.P27827.lagrange_sq_ratio
#print axioms RaneyConj29.P27827.not_equiv_up_to_rev
