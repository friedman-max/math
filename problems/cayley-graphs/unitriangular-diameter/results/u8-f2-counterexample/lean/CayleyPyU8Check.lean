/-!
# CayleyPy Growth (`arXiv:2509.19162v2`) — `U(8, ℤ/2ℤ)` Antipode Certificates & General Upper Bound

Standalone Lean 4 verification file (zero Mathlib, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`).

## Exact Scope & Honesty Statement

Conjecture 9 of Chervov et al. (`arXiv:2509.19162v2`, *CayleyPy Growth*, lines 2229–2231) states:

> The diameter of `U(n, ℤ/2ℤ)` with respect to the fundamental root transvections
> `E ± E_{i,i+1}` is equal to the number of metacyclic groups of order `2^n` (OEIS A136184).

For `n = 8`, the two independent full bitset BFS runs over all `2^28 = 268,435,456`
elements in `paper/audit_u8_full.c` establish
`diam(U(8, ℤ/2ℤ)) = 34` with exactly 3 antipodes `A₀, A₁, A₂`, whereas `A136184(8) = 37`.

**What this Lean 4 file kernel-verifies:**
1. Algebraic definitions of `Mat n` over `𝔽₂ = Bool` (with `xor` addition and `&&` multiplication),
   upper unitriangular matrices `IsUpperUnitriangular`, fundamental root transvections
   `T_i = I + E_{i,i+1}` (`i : Fin (n - 1)`), and `antiTranspose`.
2. General group/monoid properties for ALL `n`:
   - `mul_one`, `one_mul`, `mul_assoc`
   - `isUpperUnitriangular_one`, `isUpperUnitriangular_mul`, `isUpperUnitriangular_transvection`
   - `transvection_mul_self`: `T_i * T_i = I` (every generator is an involution, so oriented and
     undirected Cayley graphs coincide over `𝔽₂`)
   - `transvection_ne_one`: `T_i ≠ I`
   - `antiTranspose_involutive`, `antiTranspose_mul`, `antiTranspose_transvection`
   - `evalWord_reverse_cancel`: `(evalWord w) * (evalWord w.reverse) = I` (group inverses exist,
     so the Cayley graph is symmetric).
3. Kernel-verified `U(8, ℤ/2ℤ)` certificates (via a provably equivalent fast `Mat8` representation,
   bridged to the textbook definition `Mat 8 := Fin 8 → Fin 8 → Bool`):
   - Exact length-34 words `word0, word1, word2` (found by `paper/audit_u8_full.c`) evaluate
     (left-to-right product `T_{w_0} * T_{w_1} * ⋯ * T_{w_33}`) to `A0, A1, A2` respectively.
   - `A0, A1, A2` are pairwise distinct, upper unitriangular, and involutions (`A_k^2 = I`, `A_k ≠ I`).
   - Anti-transpose symmetries: `antiTranspose A0 = A2`, `antiTranspose A2 = A0`,
     `antiTranspose A1 = A1`.
4. General theorem for ALL `n` on the coset distance in `U(n, ℤ/2ℤ) \ U(n+1, ℤ/2ℤ)`:
   - Exact closed-form last-column distance `cosetDist v = 0` (if `v = 0`) else
     `2 * (n - firstOne v) - vecWeight v`.
   - Exact lower bound: `stepVec` changes `cosetDist` by at most `1`, so every word mapping
     `0` to `v` has length `≥ cosetDist v`.
   - Exact upper bound (constructive elimination): there is a word of length `= cosetDist v`
     clearing `v` to `0` (and hence `cosetDist v ≤ 2 * n - 1` for all `v`, so
     `diam(U(N-1)_L \ U(N)) = 2N - 3` for `N ≥ 2`, with equality at `e₀`).
   - Exact general inductive diameter upper bound for ALL `N ≥ 1`:
     every `A ∈ U(N, ℤ/2ℤ)` is expressible as a product of at most `(N - 1)^2` generators `T_i`
     (giving `diam(U(8, ℤ/2ℤ)) ≤ 49`, honestly NOT claimed as `< 37`).
5. Arithmetic verification of Hasler's closed-form formula for `A136184(8)`:
   `(((8 + 48) * 8 - 168) * 8 + 424) / 72 = 37` and `34 ≠ 37`.

**What this Lean 4 file does NOT claim to prove:**
It does **not** re-run the `2^28`-state BFS exhaustively inside the Lean kernel, so it does
not prove `diam(U(8, ℤ/2ℤ)) ≤ 36` inside Lean; that global exhaustiveness check resides in the
two independent C BFS runs in `paper/audit_u8_full.c`.
-/

namespace CayleyPyU8

/-! ## 1. Finite XOR Sums over `Bool` (`𝔽₂`) -/

/-- Sum over `Fin n` in `𝔽₂ = Bool` (using `xor`). -/
def xorFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => Bool.xor (f 0) (xorFin (fun i => f i.succ))

theorem fin_succ_eq_imp {n : Nat} {a b : Fin n} (h : a.succ = b.succ) : a = b := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp at this
  exact this

theorem xorFin_const_false : ∀ {n : Nat}, xorFin (fun (_ : Fin n) => false) = false
  | 0 => rfl
  | _ + 1 => by simp [xorFin, xorFin_const_false]

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin f = xorFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [xorFin, h 0, ih (fun i => h i.succ)]

theorem xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_false (a : Bool) : Bool.xor a false = a := by
  cases a <;> rfl

theorem false_xor (a : Bool) : Bool.xor false a = a := by
  cases a <;> rfl

theorem xor_and_right (a b c : Bool) :
    (Bool.xor a b && c) = Bool.xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_xor_right (a b c : Bool) :
    (a && Bool.xor b c) = Bool.xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorFin_and_right : ∀ {n : Nat} (f : Fin n → Bool) (c : Bool),
    (xorFin f && c) = xorFin (fun i => f i && c)
  | 0, _, _ => by simp [xorFin]
  | _ + 1, f, c => by
    simp [xorFin, xor_and_right, xorFin_and_right]

theorem and_xorFin_right : ∀ {n : Nat} (c : Bool) (f : Fin n → Bool),
    (c && xorFin f) = xorFin (fun i => c && f i)
  | 0, _, _ => by simp [xorFin]
  | _ + 1, c, f => by
    simp [xorFin, and_xor_right, and_xorFin_right]

theorem xorFin_xor : ∀ {n : Nat} (f g : Fin n → Bool),
    xorFin (fun i => Bool.xor (f i) (g i)) = Bool.xor (xorFin f) (xorFin g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [xorFin, xorFin_xor]
    cases f 0 <;> cases g 0 <;> cases xorFin (fun i => f i.succ) <;>
      cases xorFin (fun i => g i.succ) <;> rfl

theorem xorFin_swap : ∀ {m n : Nat} (f : Fin m → Fin n → Bool),
    xorFin (fun i => xorFin (fun j => f i j)) =
    xorFin (fun j => xorFin (fun i => f i j))
  | 0, _, _ => by
    simp only [xorFin]
    exact xorFin_const_false.symm
  | _ + 1, _, f => by
    simp only [xorFin]
    rw [xorFin_swap (fun i j => f i.succ j)]
    rw [← xorFin_xor]

theorem xorFin_snoc : ∀ {k : Nat} (g : Fin (k + 1) → Bool),
    xorFin g = Bool.xor (xorFin (fun i : Fin k => g i.castSucc)) (g ⟨k, by omega⟩)
  | 0, g => by simp [xorFin]
  | k + 1, g => by
    change Bool.xor (g 0) (xorFin (fun i : Fin (k + 1) => g i.succ)) =
           Bool.xor (Bool.xor (g 0) (xorFin (fun i : Fin k => g i.succ.castSucc))) (g ⟨k + 1, by omega⟩)
    rw [xorFin_snoc (fun i : Fin (k + 1) => g i.succ)]
    rw [← xor_assoc]
    rfl

theorem xorFin_reverse : ∀ {m : Nat} (f : Fin m → Bool),
    xorFin (fun k : Fin m => f ⟨m - 1 - k.val, by omega⟩) = xorFin f
  | 0, _ => rfl
  | m + 1, f => by
    rw [xorFin_snoc f]
    simp only [xorFin, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    rw [xor_comm]
    congr 1
    have hprev := xorFin_reverse (fun i : Fin m => f i.castSucc)
    have hlhs : (fun i : Fin m => f ⟨m - (i.val + 1), by omega⟩) =
                (fun k : Fin m => f (⟨m - 1 - k.val, by omega⟩ : Fin m).castSucc) := by
      funext i; congr 1; apply Fin.ext; dsimp; omega
    rw [hlhs, hprev]

theorem xorFin_eq_single : ∀ {n : Nat} (k : Fin n) (f : Fin n → Bool),
    (∀ i, i ≠ k → f i = false) → xorFin f = f k
  | 0, k, _, _ => k.elim0
  | _ + 1, k, f, h => by
    cases k using Fin.cases with
    | zero =>
      simp only [xorFin]
      have hrest : xorFin (fun i => f i.succ) = false := by
        rw [xorFin_congr (g := fun _ => false)]
        · exact xorFin_const_false
        · intro i
          exact h i.succ (Fin.succ_ne_zero i)
      simp [hrest]
    | succ k' =>
      simp only [xorFin]
      have h0 : f 0 = false := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, false_xor]
      apply xorFin_eq_single k' (fun i => f i.succ)
      intro i hi
      exact h i.succ (fun heq => hi (fin_succ_eq_imp heq))

theorem xorFin_eq_pair : ∀ {n : Nat} (k₁ k₂ : Fin n) (f : Fin n → Bool),
    k₁ ≠ k₂ → (∀ i, i ≠ k₁ → i ≠ k₂ → f i = false) → xorFin f = Bool.xor (f k₁) (f k₂)
  | 0, k₁, _, _, _, _ => k₁.elim0
  | _ + 1, k₁, k₂, f, hne, h => by
    cases k₁ using Fin.cases with
    | zero =>
      cases k₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ k₂' =>
        simp only [xorFin]
        congr 1
        apply xorFin_eq_single k₂' (fun i => f i.succ)
        intro i hi
        exact h i.succ (Fin.succ_ne_zero i) (fun heq => hi (fin_succ_eq_imp heq))
    | succ k₁' =>
      cases k₂ using Fin.cases with
      | zero =>
        simp only [xorFin]
        rw [xor_comm]
        congr 1
        apply xorFin_eq_single k₁' (fun i => f i.succ)
        intro i hi
        exact h i.succ (fun heq => hi (fin_succ_eq_imp heq)) (Fin.succ_ne_zero i)
      | succ k₂' =>
        simp only [xorFin]
        have h0 : f 0 = false := h 0 (Fin.succ_ne_zero k₁').symm (Fin.succ_ne_zero k₂').symm
        rw [h0, false_xor]
        apply xorFin_eq_pair k₁' k₂' (fun i => f i.succ) (fun heq => hne (by rw [heq]))
        intro i h1 h2
        exact h i.succ (fun heq => h1 (fin_succ_eq_imp heq)) (fun heq => h2 (fin_succ_eq_imp heq))

/-! ## 2. Matrices over `𝔽₂` and Upper Unitriangular Group `U(n, ℤ/2ℤ)` -/

/-- `n × n` matrices over `𝔽₂ = Bool`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Bool

/-- Identity matrix `I_n`. -/
def one {n : Nat} : Mat n :=
  fun i j => decide (i = j)

/-- Matrix multiplication over `𝔽₂`. -/
def mul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => xorFin (fun k => A i k && B k j)

/-- Matrix is upper unitriangular: 1s on diagonal, 0s below diagonal. -/
def IsUpperUnitriangular {n : Nat} (A : Mat n) : Prop :=
  (∀ i : Fin n, A i i = true) ∧
  (∀ i j : Fin n, j.val < i.val → A i j = false)

/-- Fundamental root transvection `T_i = I + E_{i, i+1}` for `i : Fin (n - 1)`. -/
def transvection {n : Nat} (i : Fin (n - 1)) : Mat n :=
  fun r c =>
    Bool.xor (decide (r = c)) (decide (r.val = i.val ∧ c.val = i.val + 1))

/-- Anti-transpose involution: `(antiTranspose M)_{r,c} = M_{n-1-c, n-1-r}`. -/
def antiTranspose {n : Nat} (A : Mat n) : Mat n :=
  fun r c => A ⟨n - 1 - c.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩

/-- Left-to-right product `T_{w_0} * T_{w_1} * ⋯ * T_{w_{k-1}}` in `U(n, ℤ/2ℤ)`. -/
def evalWord {n : Nat} : List (Fin (n - 1)) → Mat n
  | [] => one
  | i :: ws => mul (transvection i) (evalWord ws)

theorem mul_one {n : Nat} (A : Mat n) : mul A one = A := by
  funext i j
  change xorFin (fun k => A i k && decide (k = j)) = A i j
  rw [xorFin_eq_single j]
  · simp
  · intro k hk; simp [hk]

theorem one_mul {n : Nat} (A : Mat n) : mul one A = A := by
  funext i j
  change xorFin (fun k => decide (i = k) && A k j) = A i j
  rw [xorFin_eq_single i]
  · simp
  · intro k hk; simp [Ne.symm hk]

theorem mul_assoc {n : Nat} (A B C : Mat n) : mul (mul A B) C = mul A (mul B C) := by
  funext i j
  change xorFin (fun l => xorFin (fun k => A i k && B k l) && C l j) =
         xorFin (fun k => A i k && xorFin (fun l => B k l && C l j))
  calc xorFin (fun l => xorFin (fun k => A i k && B k l) && C l j)
      = xorFin (fun l => xorFin (fun k => (A i k && B k l) && C l j)) := by
          apply xorFin_congr; intro l; exact xorFin_and_right _ _
    _ = xorFin (fun k => xorFin (fun l => (A i k && B k l) && C l j)) :=
          xorFin_swap _
    _ = xorFin (fun k => xorFin (fun l => A i k && (B k l && C l j))) := by
          apply xorFin_congr; intro k
          apply xorFin_congr; intro l
          exact Bool.and_assoc _ _ _
    _ = xorFin (fun k => A i k && xorFin (fun l => B k l && C l j)) := by
          apply xorFin_congr; intro k
          exact (and_xorFin_right _ _).symm

theorem isUpperUnitriangular_one {n : Nat} : IsUpperUnitriangular (one (n := n)) := by
  refine ⟨fun i => by simp [one], fun i j h => by simp [one, Fin.ext_iff]; omega⟩

theorem isUpperUnitriangular_transvection {n : Nat} (i : Fin (n - 1)) :
    IsUpperUnitriangular (transvection i) := by
  constructor
  · intro r
    simp only [transvection, decide_true]
    have h : ¬(r.val = i.val ∧ r.val = i.val + 1) := by omega
    simp [h]
  · intro r c h
    simp only [transvection]
    have h1 : r ≠ c := by intro heq; subst heq; omega
    have h2 : ¬(r.val = i.val ∧ c.val = i.val + 1) := by omega
    simp [h1, h2]

theorem isUpperUnitriangular_mul {n : Nat} {A B : Mat n}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (mul A B) := by
  constructor
  · intro i
    change xorFin (fun k => A i k && B k i) = true
    rw [xorFin_eq_single i]
    · simp [hA.1 i, hB.1 i]
    · intro k hk
      by_cases hlt : k.val < i.val
      · simp [hA.2 i k hlt]
      · have hgt : i.val < k.val := by
          have : k.val ≠ i.val := fun heq => hk (Fin.ext heq)
          omega
        simp [hB.2 k i hgt]
  · intro i j hji
    change xorFin (fun k => A i k && B k j) = false
    rw [xorFin_congr (g := fun _ => false)]
    · exact xorFin_const_false
    · intro k
      by_cases hlt : k.val < i.val
      · simp [hA.2 i k hlt]
      · have hgt : j.val < k.val := by omega
        simp [hB.2 k j hgt]

/-- Left multiplication by `T_i` adds row `i + 1` to row `i` (modulo 2). -/
theorem mul_transvection_left {n : Nat} (i : Fin (n - 1)) (A : Mat n) (r c : Fin n) :
    mul (transvection i) A r c =
      if r.val = i.val then Bool.xor (A r c) (A ⟨i.val + 1, by omega⟩ c) else A r c := by
  change xorFin (fun k => transvection i r k && A k c) = _
  split
  · rename_i hr
    let k₂ : Fin n := ⟨i.val + 1, by omega⟩
    have hne : r ≠ k₂ := by intro heq; have := congrArg Fin.val heq; simp [k₂] at this; omega
    rw [xorFin_eq_pair r k₂ _ hne]
    · have hrr : transvection i r r = true := by
        simp only [transvection, decide_true]
        have : ¬(r.val = i.val ∧ r.val = i.val + 1) := by omega
        simp [this]
      have hrk : transvection i r k₂ = true := by
        simp [transvection, hne, hr, k₂]
      simp [hrr, hrk, k₂]
    · intro k hk1 hk2
      have h1 : r ≠ k := Ne.symm hk1
      have h2 : ¬(r.val = i.val ∧ k.val = i.val + 1) := by
        intro ⟨_, hkv⟩
        apply hk2
        exact Fin.ext (by simp [k₂, hkv])
      simp [transvection, h1, h2]
  · rename_i hr
    rw [xorFin_eq_single r]
    · have hrr : transvection i r r = true := by simp [transvection, hr]
      simp [hrr]
    · intro k hk
      have h1 : r ≠ k := Ne.symm hk
      simp [transvection, h1, hr]

/-- Every fundamental root transvection is an involution: `T_i^2 = I`. -/
theorem transvection_mul_self {n : Nat} (i : Fin (n - 1)) :
    mul (transvection i) (transvection i) = one := by
  funext r c
  rw [mul_transvection_left]
  split
  · rename_i hr
    have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ r := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    by_cases hrc : r = c
    · subst hrc
      simp [transvection, one, hr, hne]
    · by_cases hcv : c.val = i.val + 1
      · have hkc : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hcv.symm
        simp [transvection, one, hrc, hkc, hr, hcv]
      · have hkc : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := by
          intro h; apply hcv; exact (congrArg Fin.val h).symm
        simp [transvection, one, hrc, hkc, hcv]
  · rename_i hr
    simp [transvection, one, hr]

/-- Every fundamental root transvection is non-identity: `T_i ≠ I`. -/
theorem transvection_ne_one {n : Nat} (i : Fin (n - 1)) :
    transvection i ≠ one := by
  intro h
  have hval := congrFun (congrFun h ⟨i.val, by omega⟩) ⟨i.val + 1, by omega⟩
  simp [transvection, one, Fin.ext_iff] at hval

theorem evalWord_append {n : Nat} (u v : List (Fin (n - 1))) :
    evalWord (n := n) (u ++ v) = mul (evalWord (n := n) u) (evalWord (n := n) v) := by
  induction u with
  | nil => simp [evalWord, one_mul]
  | cons i u ih =>
    simp only [List.cons_append, evalWord, ih, mul_assoc]

theorem evalWord_reverse_cancel {n : Nat} (w : List (Fin (n - 1))) :
    mul (evalWord (n := n) w) (evalWord (n := n) w.reverse) = one := by
  induction w with
  | nil => simp [evalWord, one_mul]
  | cons i w ih =>
    simp only [evalWord, List.reverse_cons, evalWord_append]
    calc mul (mul (transvection i) (evalWord w)) (mul (evalWord w.reverse) (mul (transvection i) one))
        = mul (transvection i) (mul (mul (evalWord w) (evalWord w.reverse)) (transvection i)) := by
            simp only [mul_one, mul_assoc]
      _ = mul (transvection i) (mul one (transvection i)) := by rw [ih]
      _ = mul (transvection i) (transvection i) := by rw [one_mul]
      _ = one := transvection_mul_self i

theorem antiTranspose_involutive {n : Nat} (A : Mat n) :
    antiTranspose (antiTranspose A) = A := by
  funext r c
  simp only [antiTranspose]
  congr 1 <;> exact Fin.ext (by dsimp; omega)

theorem antiTranspose_mul {n : Nat} (A B : Mat n) :
    antiTranspose (mul A B) = mul (antiTranspose B) (antiTranspose A) := by
  funext r c
  simp only [antiTranspose, mul]
  rw [← xorFin_reverse (fun k : Fin n =>
    A ⟨n - 1 - c.val, by omega⟩ k && B k ⟨n - 1 - r.val, by omega⟩)]
  apply xorFin_congr
  intro k
  exact Bool.and_comm _ _

theorem antiTranspose_transvection {n : Nat} (i : Fin (n - 1)) :
    antiTranspose (transvection i) = transvection ⟨n - 2 - i.val, by omega⟩ := by
  funext r c
  simp only [antiTranspose, transvection, Fin.ext_iff]
  have h1 : (n - 1 - c.val = n - 1 - r.val) ↔ (r.val = c.val) := by omega
  have h2 : (n - 1 - c.val = i.val ∧ n - 1 - r.val = i.val + 1) ↔
            (r.val = n - 2 - i.val ∧ c.val = n - 2 - i.val + 1) := by omega
  simp [h1, h2]

/-! ## 3. Fast `Mat8` Shadow Type and Kernel-Checked `U(8, ℤ/2ℤ)` Antipode Certificates -/

/-- Fast non-recursive 8-bit row representation for kernel evaluation. -/
structure Row8 where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool
  c5 : Bool
  c6 : Bool
  c7 : Bool
  deriving DecidableEq, Repr

/-- Fast non-recursive `8 × 8` matrix over `𝔽₂`. -/
structure Mat8 where
  r0 : Row8
  r1 : Row8
  r2 : Row8
  r3 : Row8
  r4 : Row8
  r5 : Row8
  r6 : Row8
  r7 : Row8
  deriving DecidableEq, Repr

def Row8.get (row : Row8) (c : Fin 8) : Bool :=
  match c with
  | ⟨0, _⟩ => row.c0
  | ⟨1, _⟩ => row.c1
  | ⟨2, _⟩ => row.c2
  | ⟨3, _⟩ => row.c3
  | ⟨4, _⟩ => row.c4
  | ⟨5, _⟩ => row.c5
  | ⟨6, _⟩ => row.c6
  | ⟨7, _⟩ => row.c7

def Row8.xor (a b : Row8) : Row8 :=
  ⟨Bool.xor a.c0 b.c0, Bool.xor a.c1 b.c1, Bool.xor a.c2 b.c2, Bool.xor a.c3 b.c3,
   Bool.xor a.c4 b.c4, Bool.xor a.c5 b.c5, Bool.xor a.c6 b.c6, Bool.xor a.c7 b.c7⟩

def Mat8.getRow (M : Mat8) (r : Fin 8) : Row8 :=
  match r with
  | ⟨0, _⟩ => M.r0
  | ⟨1, _⟩ => M.r1
  | ⟨2, _⟩ => M.r2
  | ⟨3, _⟩ => M.r3
  | ⟨4, _⟩ => M.r4
  | ⟨5, _⟩ => M.r5
  | ⟨6, _⟩ => M.r6
  | ⟨7, _⟩ => M.r7

/-- Interpretation map from the fast representation `Mat8` to `Mat 8`. -/
def Mat8.toMat (M : Mat8) : Mat 8 :=
  fun r c => (M.getRow r).get c

theorem Row8.get_xor (a b : Row8) (c : Fin 8) :
    (a.xor b).get c = Bool.xor (a.get c) (b.get c) := by
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

def Mat8.one : Mat8 :=
  ⟨⟨true,  false, false, false, false, false, false, false⟩,
   ⟨false, true,  false, false, false, false, false, false⟩,
   ⟨false, false, true,  false, false, false, false, false⟩,
   ⟨false, false, false, true,  false, false, false, false⟩,
   ⟨false, false, false, false, true,  false, false, false⟩,
   ⟨false, false, false, false, false, true,  false, false⟩,
   ⟨false, false, false, false, false, false, true,  false⟩,
   ⟨false, false, false, false, false, false, false, true ⟩⟩

def Mat8.leftMulT (M : Mat8) (i : Fin 7) : Mat8 :=
  match i with
  | ⟨0, _⟩ => { M with r0 := M.r0.xor M.r1 }
  | ⟨1, _⟩ => { M with r1 := M.r1.xor M.r2 }
  | ⟨2, _⟩ => { M with r2 := M.r2.xor M.r3 }
  | ⟨3, _⟩ => { M with r3 := M.r3.xor M.r4 }
  | ⟨4, _⟩ => { M with r4 := M.r4.xor M.r5 }
  | ⟨5, _⟩ => { M with r5 := M.r5.xor M.r6 }
  | ⟨6, _⟩ => { M with r6 := M.r6.xor M.r7 }

def Mat8.evalWord : List (Fin 7) → Mat8
  | [] => Mat8.one
  | i :: ws => (Mat8.evalWord ws).leftMulT i

theorem Mat8.toMat_one : Mat8.one.toMat = CayleyPyU8.one (n := 8) := by
  funext r c
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨7, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩
  | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩
  | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨7, _⟩
  | ⟨7, _⟩, ⟨0, _⟩ | ⟨7, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩
  | ⟨7, _⟩, ⟨4, _⟩ | ⟨7, _⟩, ⟨5, _⟩ | ⟨7, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ => rfl

theorem Mat8.toMat_leftMulT (M : Mat8) (i : Fin 7) :
    (M.leftMulT i).toMat = CayleyPyU8.mul (transvection (n := 8) i) M.toMat := by
  funext r c
  rw [mul_transvection_left]
  match i, r with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨7, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩
  | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩
  | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨7, _⟩ =>
    simp [Mat8.leftMulT, Mat8.toMat, Mat8.getRow, Row8.get_xor]

theorem Mat8.toMat_evalWord (w : List (Fin 7)) :
    (Mat8.evalWord w).toMat = CayleyPyU8.evalWord (n := 8) w := by
  induction w with
  | nil => exact Mat8.toMat_one
  | cons i ws ih =>
    simp only [Mat8.evalWord, CayleyPyU8.evalWord, Mat8.toMat_leftMulT, ih]

/-- Fast matrix multiplication on `Mat8`. -/
def Row8.dotCol (row col : Row8) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (row.c0 && col.c0) (row.c1 && col.c1))
                     (Bool.xor (row.c2 && col.c2) (row.c3 && col.c3)))
           (Bool.xor (Bool.xor (row.c4 && col.c4) (row.c5 && col.c5))
                     (Bool.xor (row.c6 && col.c6) (row.c7 && col.c7)))

def Mat8.col (M : Mat8) (c : Fin 8) : Row8 :=
  ⟨M.r0.get c, M.r1.get c, M.r2.get c, M.r3.get c,
   M.r4.get c, M.r5.get c, M.r6.get c, M.r7.get c⟩

def Mat8.mulRow (row : Row8) (B : Mat8) : Row8 :=
  ⟨row.dotCol (B.col 0), row.dotCol (B.col 1), row.dotCol (B.col 2), row.dotCol (B.col 3),
   row.dotCol (B.col 4), row.dotCol (B.col 5), row.dotCol (B.col 6), row.dotCol (B.col 7)⟩

def Mat8.mul (A B : Mat8) : Mat8 :=
  ⟨Mat8.mulRow A.r0 B, Mat8.mulRow A.r1 B, Mat8.mulRow A.r2 B, Mat8.mulRow A.r3 B,
   Mat8.mulRow A.r4 B, Mat8.mulRow A.r5 B, Mat8.mulRow A.r6 B, Mat8.mulRow A.r7 B⟩

theorem Row8.dotCol_eq (row col : Row8) :
    row.dotCol col = xorFin (fun k : Fin 8 => row.get k && col.get k) := by
  simp only [Row8.dotCol, xorFin, Row8.get, Fin.succ, xor_assoc, xor_false]

theorem Mat8.get_col (B : Mat8) (c k : Fin 8) : (B.col c).get k = B.toMat k c := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem Mat8.toMat_mul (A B : Mat8) :
    (A.mul B).toMat = CayleyPyU8.mul (n := 8) A.toMat B.toMat := by
  funext r c
  have hrow : (A.mul B).getRow r = Mat8.mulRow (A.getRow r) B := by
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  have hget : (Mat8.mulRow (A.getRow r) B).get c = (A.getRow r).dotCol (B.col c) := by
    match c with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  change ((A.mul B).getRow r).get c = xorFin (fun k : Fin 8 => (A.getRow r).get k && B.toMat k c)
  rw [hrow, hget, Row8.dotCol_eq]
  apply xorFin_congr
  intro k
  rw [Mat8.get_col]

def Mat8.antiTranspose (M : Mat8) : Mat8 :=
  ⟨⟨M.r7.c7, M.r6.c7, M.r5.c7, M.r4.c7, M.r3.c7, M.r2.c7, M.r1.c7, M.r0.c7⟩,
   ⟨M.r7.c6, M.r6.c6, M.r5.c6, M.r4.c6, M.r3.c6, M.r2.c6, M.r1.c6, M.r0.c6⟩,
   ⟨M.r7.c5, M.r6.c5, M.r5.c5, M.r4.c5, M.r3.c5, M.r2.c5, M.r1.c5, M.r0.c5⟩,
   ⟨M.r7.c4, M.r6.c4, M.r5.c4, M.r4.c4, M.r3.c4, M.r2.c4, M.r1.c4, M.r0.c4⟩,
   ⟨M.r7.c3, M.r6.c3, M.r5.c3, M.r4.c3, M.r3.c3, M.r2.c3, M.r1.c3, M.r0.c3⟩,
   ⟨M.r7.c2, M.r6.c2, M.r5.c2, M.r4.c2, M.r3.c2, M.r2.c2, M.r1.c2, M.r0.c2⟩,
   ⟨M.r7.c1, M.r6.c1, M.r5.c1, M.r4.c1, M.r3.c1, M.r2.c1, M.r1.c1, M.r0.c1⟩,
   ⟨M.r7.c0, M.r6.c0, M.r5.c0, M.r4.c0, M.r3.c0, M.r2.c0, M.r1.c0, M.r0.c0⟩⟩

theorem Mat8.toMat_antiTranspose (M : Mat8) :
    M.antiTranspose.toMat = CayleyPyU8.antiTranspose (n := 8) M.toMat := by
  funext r c
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨7, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩
  | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩
  | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨7, _⟩
  | ⟨7, _⟩, ⟨0, _⟩ | ⟨7, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩
  | ⟨7, _⟩, ⟨4, _⟩ | ⟨7, _⟩, ⟨5, _⟩ | ⟨7, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ => rfl

/-- Antipode 0: `I + E_{0,2} + E_{0,7} + E_{1,6} + E_{3,5} + E_{3,7}`. -/
def A0_fast : Mat8 :=
  ⟨⟨true,  false, true,  false, false, false, false, true ⟩,
   ⟨false, true,  false, false, false, false, true,  false⟩,
   ⟨false, false, true,  false, false, false, false, false⟩,
   ⟨false, false, false, true,  false, true,  false, true ⟩,
   ⟨false, false, false, false, true,  false, false, false⟩,
   ⟨false, false, false, false, false, true,  false, false⟩,
   ⟨false, false, false, false, false, false, true,  false⟩,
   ⟨false, false, false, false, false, false, false, true ⟩⟩

/-- Antipode 1: `I + E_{0,3} + E_{0,7} + E_{1,6} + E_{2,5} + E_{4,7}` (self-anti-transpose). -/
def A1_fast : Mat8 :=
  ⟨⟨true,  false, false, true,  false, false, false, true ⟩,
   ⟨false, true,  false, false, false, false, true,  false⟩,
   ⟨false, false, true,  false, false, true,  false, false⟩,
   ⟨false, false, false, true,  false, false, false, false⟩,
   ⟨false, false, false, false, true,  false, false, true ⟩,
   ⟨false, false, false, false, false, true,  false, false⟩,
   ⟨false, false, false, false, false, false, true,  false⟩,
   ⟨false, false, false, false, false, false, false, true ⟩⟩

/-- Antipode 2: `I + E_{0,4} + E_{0,7} + E_{1,6} + E_{2,4} + E_{5,7}` (anti-transpose of `A0`). -/
def A2_fast : Mat8 :=
  ⟨⟨true,  false, false, false, true,  false, false, true ⟩,
   ⟨false, true,  false, false, false, false, true,  false⟩,
   ⟨false, false, true,  false, true,  false, false, false⟩,
   ⟨false, false, false, true,  false, false, false, false⟩,
   ⟨false, false, false, false, true,  false, false, false⟩,
   ⟨false, false, false, false, false, true,  false, true ⟩,
   ⟨false, false, false, false, false, false, true,  false⟩,
   ⟨false, false, false, false, false, false, false, true ⟩⟩

def A0 : Mat 8 := A0_fast.toMat
def A1 : Mat 8 := A1_fast.toMat
def A2 : Mat 8 := A2_fast.toMat

/-- Exact length-34 words found by `paper/audit_u8_full.c` (left-to-right product). -/
def word0 : List (Fin 7) :=
  [3, 4, 3, 2, 0, 1, 2, 3, 4, 5, 6, 4, 5, 3, 4, 2, 0, 1, 2, 3, 4, 5, 6, 4, 5, 3, 1, 2, 1, 0, 1, 2, 1, 0]

def word1 : List (Fin 7) :=
  [5, 6, 4, 3, 2, 1, 2, 3, 4, 5, 3, 4, 3, 2, 3, 4, 0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 0, 1, 2, 3, 2, 0, 1, 0]

def word2 : List (Fin 7) :=
  [3, 4, 5, 4, 2, 3, 4, 5, 6, 5, 4, 2, 1, 2, 3, 4, 5, 2, 1, 0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 4, 3, 2, 1, 0]

theorem word0_length : word0.length = 34 := rfl
theorem word1_length : word1.length = 34 := rfl
theorem word2_length : word2.length = 34 := rfl

theorem evalWord_word0 : evalWord (n := 8) word0 = A0 := by
  rw [← Mat8.toMat_evalWord]
  exact congrArg Mat8.toMat (by rfl : Mat8.evalWord word0 = A0_fast)

theorem evalWord_word1 : evalWord (n := 8) word1 = A1 := by
  rw [← Mat8.toMat_evalWord]
  exact congrArg Mat8.toMat (by rfl : Mat8.evalWord word1 = A1_fast)

theorem evalWord_word2 : evalWord (n := 8) word2 = A2 := by
  rw [← Mat8.toMat_evalWord]
  exact congrArg Mat8.toMat (by rfl : Mat8.evalWord word2 = A2_fast)

theorem A0_upperUnitriangular : IsUpperUnitriangular A0 := by
  constructor <;> decide

theorem A1_upperUnitriangular : IsUpperUnitriangular A1 := by
  constructor <;> decide

theorem A2_upperUnitriangular : IsUpperUnitriangular A2 := by
  constructor <;> decide

theorem A0_ne_A1 : A0 ≠ A1 := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [A0, A1, A0_fast, A1_fast, Mat8.toMat, Mat8.getRow, Row8.get] at this

theorem A0_ne_A2 : A0 ≠ A2 := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [A0, A2, A0_fast, A2_fast, Mat8.toMat, Mat8.getRow, Row8.get] at this

theorem A1_ne_A2 : A1 ≠ A2 := by
  intro h
  have := congrFun (congrFun h 0) 3
  simp [A1, A2, A1_fast, A2_fast, Mat8.toMat, Mat8.getRow, Row8.get] at this

theorem A0_ne_one : A0 ≠ one (n := 8) := by
  intro h
  have := congrFun (congrFun h 0) 7
  simp [A0, A0_fast, Mat8.toMat, Mat8.getRow, Row8.get, one] at this

theorem A1_ne_one : A1 ≠ one (n := 8) := by
  intro h
  have := congrFun (congrFun h 0) 7
  simp [A1, A1_fast, Mat8.toMat, Mat8.getRow, Row8.get, one] at this

theorem A2_ne_one : A2 ≠ one (n := 8) := by
  intro h
  have := congrFun (congrFun h 0) 7
  simp [A2, A2_fast, Mat8.toMat, Mat8.getRow, Row8.get, one] at this

theorem A0_involution : mul A0 A0 = one (n := 8) := by
  rw [show A0 = A0_fast.toMat from rfl, ← Mat8.toMat_mul, ← Mat8.toMat_one]
  exact congrArg Mat8.toMat (by decide : A0_fast.mul A0_fast = Mat8.one)

theorem A1_involution : mul A1 A1 = one (n := 8) := by
  rw [show A1 = A1_fast.toMat from rfl, ← Mat8.toMat_mul, ← Mat8.toMat_one]
  exact congrArg Mat8.toMat (by decide : A1_fast.mul A1_fast = Mat8.one)

theorem A2_involution : mul A2 A2 = one (n := 8) := by
  rw [show A2 = A2_fast.toMat from rfl, ← Mat8.toMat_mul, ← Mat8.toMat_one]
  exact congrArg Mat8.toMat (by decide : A2_fast.mul A2_fast = Mat8.one)

theorem antiTranspose_A0 : antiTranspose A0 = A2 := by
  rw [show A0 = A0_fast.toMat from rfl, show A2 = A2_fast.toMat from rfl, ← Mat8.toMat_antiTranspose]
  exact congrArg Mat8.toMat (by rfl : A0_fast.antiTranspose = A2_fast)

theorem antiTranspose_A2 : antiTranspose A2 = A0 := by
  rw [show A0 = A0_fast.toMat from rfl, show A2 = A2_fast.toMat from rfl, ← Mat8.toMat_antiTranspose]
  exact congrArg Mat8.toMat (by rfl : A2_fast.antiTranspose = A0_fast)

theorem antiTranspose_A1 : antiTranspose A1 = A1 := by
  rw [show A1 = A1_fast.toMat from rfl, ← Mat8.toMat_antiTranspose]
  exact congrArg Mat8.toMat (by rfl : A1_fast.antiTranspose = A1_fast)

/-- Verify every generator `T_i` (`i : Fin 7`) in `U(8, ℤ/2ℤ)` is a nontrivial involution. -/
theorem U8_generators_involutions (i : Fin 7) :
    mul (transvection (n := 8) i) (transvection (n := 8) i) = one (n := 8) ∧
    transvection (n := 8) i ≠ one (n := 8) :=
  ⟨transvection_mul_self (n := 8) i, transvection_ne_one (n := 8) i⟩

/-! ## 4. General Exact Last-Column Coset Distance & Inductive Diameter Upper Bound

For `U(n+1, ℤ/2ℤ)`, left multiplication by `T_i` (`i : Fin n`) acts on the first `n` entries
of the last column `v : Fin n → Bool` (with implicit bottom entry `v_n = true`) by:
  - `stepVec v i` flips `v_i` with `v_{i+1}` (or `true` when `i = n - 1`).

We prove for ALL `n : Nat` and ALL `v : Fin n → Bool`:
1. Exact formula: `cosetDist v = 0` if `v = 0`, else `2 * (n - firstOne v) - vecWeight v`.
2. **Exact lower bound:** `stepVec` changes `cosetDist` by at most `1`, so every word mapping
   `0` to `v` has length `≥ cosetDist v`.
3. **Exact upper bound:** an explicit constructive elimination word of length `= cosetDist v`
   clears `v` to `0` (hence `cosetDist v ≤ 2 * n - 1`).
4. **General inductive upper bound:** every `A ∈ U(N, ℤ/2ℤ)` (`N ≥ 1`) equals `evalWord w`
   for some word `w` with `w.length ≤ (N - 1)^2` (so `diam(U(8, ℤ/2ℤ)) ≤ 49`).
-/

/-- Action of left multiplication by `T_i` (`i : Fin n`) on the top `n` entries of the last column. -/
def stepVec {n : Nat} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun r =>
    if r.val = i.val then
      Bool.xor (v r) (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true)
    else
      v r

theorem stepVec_involutive {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    stepVec (stepVec v i) i = v := by
  funext r
  simp only [stepVec]
  split
  · have hnext : ¬(i.val + 1 = i.val) := by omega
    by_cases h : i.val + 1 < n
    · simp only [h, ↓reduceDIte, hnext, ↓reduceIte]
      cases v r <;> cases v ⟨i.val + 1, h⟩ <;> rfl
    · simp only [h, ↓reduceDIte]
      cases v r <;> rfl
  · rfl

def applyVecWord {n : Nat} : List (Fin n) → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | i :: ws, v => stepVec (applyVecWord ws v) i

theorem applyVecWord_append {n : Nat} (u t : List (Fin n)) (x : Fin n → Bool) :
    applyVecWord (u ++ t) x = applyVecWord u (applyVecWord t x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [applyVecWord, ih]

/-- Hamming weight of `v : Fin n → Bool`. -/
def vecWeight : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + vecWeight (fun i => v i.succ)

/-- Index of the first `true` entry in `v` (returns `n` if `v` is identically `false`). -/
def firstOne : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => if v 0 then 0 else firstOne (fun i => v i.succ) + 1

/-- Exact closed-form coset distance `d_L(v)` in `U(n)_L \ U(n+1, ℤ/2ℤ)`. -/
def cosetDist {n : Nat} (v : Fin n → Bool) : Nat :=
  if firstOne v = n then 0 else 2 * (n - firstOne v) - vecWeight v

theorem firstOne_le : ∀ {n : Nat} (v : Fin n → Bool), firstOne v ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, v => by
    simp only [firstOne]
    split
    · omega
    · have := firstOne_le (fun i => v i.succ); omega

theorem firstOne_eq_n_iff : ∀ {n : Nat} (v : Fin n → Bool),
    firstOne v = n ↔ (∀ i : Fin n, v i = false)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, v => by
    simp only [firstOne]
    split
    · rename_i h0
      constructor
      · omega
      · intro h; simp [h 0] at h0
    · rename_i h0
      constructor
      · intro heq i
        cases i using Fin.cases with
        | zero => cases hv : v 0 <;> simp_all
        | succ i' =>
          have hsub : firstOne (fun j => v j.succ) = n := by omega
          exact (firstOne_eq_n_iff (fun j => v j.succ)).mp hsub i'
      · intro h
        have hsub : firstOne (fun j => v j.succ) = n :=
          (firstOne_eq_n_iff (fun j => v j.succ)).mpr (fun j => h j.succ)
        omega

theorem firstOne_true : ∀ {n : Nat} (v : Fin n → Bool) (h : firstOne v < n),
    v ⟨firstOne v, h⟩ = true
  | 0, _, h => by omega
  | n + 1, v, h => by
    simp only [firstOne] at h ⊢
    split at h
    · rename_i h0; simp [h0]
    · rename_i h0
      have hsub : firstOne (fun j => v j.succ) < n := by omega
      have ih := firstOne_true (fun j => v j.succ) hsub
      simpa [h0] using ih

theorem before_firstOne_false : ∀ {n : Nat} (v : Fin n → Bool) (i : Fin n),
    i.val < firstOne v → v i = false
  | 0, _, i, _ => i.elim0
  | _ + 1, v, i, h => by
    simp only [firstOne] at h
    split at h
    · omega
    · rename_i h0
      cases i using Fin.cases with
      | zero => cases hv : v 0 <;> simp_all
      | succ i' =>
        apply before_firstOne_false (fun j => v j.succ) i'
        simp only [Fin.val_succ] at h
        omega

theorem vecWeight_le_tail : ∀ {n : Nat} (v : Fin n → Bool),
    vecWeight v ≤ n - firstOne v
  | 0, _ => Nat.le_refl 0
  | n + 1, v => by
    simp only [vecWeight, firstOne]
    have ih := vecWeight_le_tail (fun j => v j.succ)
    have hfl := firstOne_le (fun j => v j.succ)
    cases h0 : v 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.add_sub_add_right]
      exact ih
    · simp only [↓reduceIte]; omega

theorem vecWeight_eq_zero_iff : ∀ {n : Nat} (v : Fin n → Bool),
    vecWeight v = 0 ↔ firstOne v = n
  | 0, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, v => by
    simp only [vecWeight, firstOne]
    have ih := vecWeight_eq_zero_iff (fun j => v j.succ)
    cases h0 : v 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      constructor
      · intro h; rw [ih.mp h]
      · intro h; exact ih.mpr (Nat.add_right_cancel h)
    · simp

theorem vecWeight_update_flip : ∀ {n : Nat} (v : Fin n → Bool) (k : Fin n),
    vecWeight (fun r => if r = k then !v r else v r) =
      if v k then vecWeight v - 1 else vecWeight v + 1
  | 0, _, k => k.elim0
  | _ + 1, v, k => by
    cases k using Fin.cases with
    | zero =>
      simp only [vecWeight, ↓reduceIte]
      have hrest : (fun i : Fin _ => if i.succ = 0 then !v i.succ else v i.succ) =
                   (fun i => v i.succ) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [hrest]
      cases v 0 <;> simp <;> omega
    | succ k' =>
      have h0ne : (0 : Fin (_ + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [vecWeight, h0ne, ↓reduceIte]
      have ih := vecWeight_update_flip (fun i => v i.succ) k'
      have hrest : (fun i : Fin _ => if i.succ = k'.succ then !v i.succ else v i.succ) =
                   (fun i => if i = k' then !v i.succ else v i.succ) := by
        funext i
        by_cases heq : i = k'
        · subst heq; simp
        · have : i.succ ≠ k'.succ := fun h => heq (fin_succ_eq_imp h)
          simp [heq, this]
      rw [hrest, ih]
      cases h0 : v 0 <;> cases hk : v k'.succ
      · simp
      · have hpos : 1 ≤ vecWeight (fun i => v i.succ) := by
          have : vecWeight (fun i => v i.succ) ≠ 0 := by
            intro hz
            have := (firstOne_eq_n_iff (fun i => v i.succ)).mp ((vecWeight_eq_zero_iff _).mp hz) k'
            simp [hk] at this
          omega
        simp
      · simp; omega
      · have hpos : 1 ≤ vecWeight (fun i => v i.succ) := by
          have : vecWeight (fun i => v i.succ) ≠ 0 := by
            intro hz
            have := (firstOne_eq_n_iff (fun i => v i.succ)).mp ((vecWeight_eq_zero_iff _).mp hz) k'
            simp [hk] at this
          omega
        simp; omega

theorem firstOne_of_eq_false_before : ∀ {n : Nat} (v : Fin n → Bool) (k : Fin n),
    v k = true → (∀ i : Fin n, i.val < k.val → v i = false) → firstOne v = k.val
  | 0, _, k, _, _ => k.elim0
  | _ + 1, v, k, hk, hbef => by
    cases k using Fin.cases with
    | zero => simp [firstOne, hk]
    | succ k' =>
      have h0 : v 0 = false := hbef 0 (by simp)
      simp only [firstOne, h0, Bool.false_eq_true, ↓reduceIte]
      have ih := firstOne_of_eq_false_before (fun i => v i.succ) k' hk
        (fun i hi => hbef i.succ (by simp [Fin.val_succ]; omega))
      simp [Fin.val_succ, ih]

theorem stepVec_eq_self_of_false {n : Nat} (v : Fin n → Bool) (i : Fin n)
    (hf : (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true) = false) :
    stepVec v i = v := by
  funext r
  simp only [stepVec]
  split
  · simp [hf]
  · rfl

theorem stepVec_eq_flip_of_true {n : Nat} (v : Fin n → Bool) (i : Fin n)
    (ht : (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true) = true) :
    stepVec v i = fun r => if r = i then !v r else v r := by
  funext r
  simp only [stepVec, ht]
  by_cases heq : r = i
  · subst heq; simp
  · have hne : r.val ≠ i.val := fun h => heq (Fin.ext h)
    simp [heq, hne]

/-- Every single generator step increases `cosetDist` by at most `1`. -/
theorem cosetDist_step_le {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    cosetDist (stepVec v i) ≤ cosetDist v + 1 := by
  by_cases ht : (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true) = true
  · let v' := stepVec v i
    change cosetDist v' ≤ cosetDist v + 1
    have hv' : v' = fun r => if r = i then !v r else v r := stepVec_eq_flip_of_true v i ht
    have hwt : vecWeight v' = if v i then vecWeight v - 1 else vecWeight v + 1 := by
      rw [hv']; exact vecWeight_update_flip v i
    have hle_v := vecWeight_le_tail v
    have hfl_v := firstOne_le v
    by_cases hv0 : firstOne v = n
    · have hvi : v i = false := (firstOne_eq_n_iff v).mp hv0 i
      have hi_last : i.val = n - 1 := by
        by_cases hlt : i.val + 1 < n
        · simp only [hlt, ↓reduceDIte] at ht
          have := (firstOne_eq_n_iff v).mp hv0 ⟨i.val + 1, hlt⟩
          simp [this] at ht
        · omega
      have hf' : firstOne v' = i.val := by
        apply firstOne_of_eq_false_before v' i
        · simp [hv', hvi]
        · intro j hj
          have hne : j ≠ i := by intro h; subst h; omega
          simp [hv', hne, (firstOne_eq_n_iff v).mp hv0 j]
      have hw0 : vecWeight v = 0 := (vecWeight_eq_zero_iff v).mpr hv0
      simp only [cosetDist, hv0, ↓reduceIte, hf', hwt, hvi, Bool.false_eq_true, hw0]
      have hne_i : i.val ≠ n := by omega
      simp only [hne_i, ↓reduceIte]
      omega
    · have hfl_lt : firstOne v < n := by omega
      have hw_pos : vecWeight v ≥ 1 := by
        have : vecWeight v ≠ 0 := fun h => hv0 ((vecWeight_eq_zero_iff v).mp h)
        omega
      by_cases hvi : v i = true
      · have hfl_le_i : firstOne v ≤ i.val := by
          by_cases hgt : i.val < firstOne v
          · have := before_firstOne_false v i hgt
            simp [this] at hvi
          · omega
        by_cases hf'_eq : firstOne v' = n
        · simp only [cosetDist, hf'_eq, hv0, ↓reduceIte]
          omega
        · by_cases heq_fi : i.val = firstOne v
          · have hlt : i.val + 1 < n := by
              by_cases hnot : i.val + 1 < n
              · exact hnot
              · exfalso
                apply hf'_eq
                rw [firstOne_eq_n_iff]
                intro j
                by_cases hj : j = i
                · simp [hv', hj, hvi]
                · have hjl : j.val < i.val := by
                    have : j.val ≠ i.val := fun h => hj (Fin.ext h)
                    omega
                  simp [hv', hj, before_firstOne_false v j (by omega)]
            have hnext_true : v' ⟨i.val + 1, hlt⟩ = true := by
              have hne : (⟨i.val + 1, hlt⟩ : Fin n) ≠ i := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [hv', hne, ↓reduceIte]
              simpa [hlt] using ht
            have hf' : firstOne v' = i.val + 1 := by
              apply firstOne_of_eq_false_before v' ⟨i.val + 1, hlt⟩ hnext_true
              intro j hj
              by_cases hji : j = i
              · simp [hv', hji, hvi]
              · have hjl : j.val < i.val := by
                  have : j.val ≠ i.val := fun h => hji (Fin.ext h)
                  dsimp at hj; omega
                simp [hv', hji, before_firstOne_false v j (by omega)]
            simp only [cosetDist, hv0, ↓reduceIte, hf', hwt, hvi]
            have hne1 : i.val + 1 ≠ n := by omega
            simp only [hne1, ↓reduceIte]
            omega
          · have hlt_fi : firstOne v < i.val := by omega
            have hf' : firstOne v' = firstOne v := by
              apply firstOne_of_eq_false_before v' ⟨firstOne v, hfl_lt⟩
              · have hne : (⟨firstOne v, hfl_lt⟩ : Fin n) ≠ i := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [hv', hne, firstOne_true v hfl_lt]
              · intro j hj
                have hne : j ≠ i := by intro h; subst h; dsimp at hj; omega
                simp [hv', hne, before_firstOne_false v j (by dsimp at hj; exact hj)]
            simp only [cosetDist, hv0, ↓reduceIte, hf', hwt, hvi]
            omega
      · have hvi_f : v i = false := by cases hv : v i <;> simp_all
        have hwt' : vecWeight v' = vecWeight v + 1 := by simp [hwt, hvi_f]
        have hf'_ne : firstOne v' ≠ n := by
          intro h
          have : v' i = false := (firstOne_eq_n_iff v').mp h i
          simp [hv', hvi_f] at this
        by_cases hlt_fi : i.val < firstOne v
        · have hsucc_eq : i.val + 1 = firstOne v := by
            have hlt : i.val + 1 < n := by omega
            have hnt : v ⟨i.val + 1, hlt⟩ = true := by simpa [hlt] using ht
            by_cases hlt2 : i.val + 1 < firstOne v
            · have := before_firstOne_false v ⟨i.val + 1, hlt⟩ hlt2
              simp [this] at hnt
            · omega
          have hf' : firstOne v' = i.val := by
            apply firstOne_of_eq_false_before v' i
            · simp [hv', hvi_f]
            · intro j hj
              have hne : j ≠ i := by intro h; subst h; omega
              simp [hv', hne, before_firstOne_false v j (by omega)]
          simp only [cosetDist, hv0, ↓reduceIte, hf', hwt']
          have hne_i : i.val ≠ n := by omega
          simp only [hne_i, ↓reduceIte]
          omega
        · have hf' : firstOne v' = firstOne v := by
            apply firstOne_of_eq_false_before v' ⟨firstOne v, hfl_lt⟩
            · have hne : (⟨firstOne v, hfl_lt⟩ : Fin n) ≠ i := by
                intro h; have := congrArg Fin.val h; dsimp at this
                have hv_t := firstOne_true v hfl_lt
                have hi_eq : (⟨firstOne v, hfl_lt⟩ : Fin n) = i := h
                rw [hi_eq] at hv_t; simp [hvi_f] at hv_t
              simp [hv', hne, firstOne_true v hfl_lt]
            · intro j hj
              have hne : j ≠ i := by intro h; subst h; dsimp at hj; omega
              simp [hv', hne, before_firstOne_false v j (by dsimp at hj; exact hj)]
          simp only [cosetDist, hv0, ↓reduceIte, hf', hwt']
          omega
  · have hf : (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true) = false := by
      cases hval : (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else true) <;> simp_all
    rw [stepVec_eq_self_of_false v i hf]
    omega

/-- **Exact lower bound (all `n`):** any word mapping the zero vector to `v` has length `≥ cosetDist v`. -/
theorem cosetDist_lower_bound {n : Nat} (w : List (Fin n)) :
    cosetDist (applyVecWord w (fun _ => false)) ≤ w.length := by
  induction w with
  | nil =>
    have hf : firstOne (fun (_ : Fin n) => false) = n :=
      (firstOne_eq_n_iff _).mpr (fun _ => rfl)
    simp [applyVecWord, cosetDist, hf]
  | cons i ws ih =>
    have hstep := cosetDist_step_le (applyVecWord ws (fun _ => false)) i
    simp only [applyVecWord, List.length_cons]
    omega

/-- Number of `true` entries in `v` at indices `≥ k`. -/
def suffixWeight {n : Nat} (v : Fin n → Bool) (k : Nat) : Nat :=
  if h : k < n then
    (if v ⟨k, h⟩ then 1 else 0) + suffixWeight v (k + 1)
  else
    0
termination_by n - k

/-- Downward sweep filling `[k, n)` with `true` using one generator per `false` entry in `[k, n)`. -/
def fillWord {n : Nat} (v : Fin n → Bool) (k : Nat) : List (Fin n) :=
  if h : k < n then
    let tail := fillWord v (k + 1)
    if v ⟨k, h⟩ then tail else ⟨k, h⟩ :: tail
  else
    []
termination_by n - k

/-- Upward sweep clearing an all-`true` suffix `[k, n)` to all-`false` in `n - k` steps. -/
def clearWord {n : Nat} (k : Nat) : List (Fin n) :=
  if h : k < n then
    clearWord (k + 1) ++ [⟨k, h⟩]
  else
    []
termination_by n - k

theorem clearWord_length {n : Nat} (k : Nat) : (clearWord (n := n) k).length = n - k := by
  unfold clearWord
  split
  · rename_i hlt
    simp only [List.length_append, List.length_singleton]
    have ih := clearWord_length (n := n) (k + 1)
    omega
  · simp only [List.length_nil]; omega
termination_by n - k

theorem fillWord_spec {n : Nat} (v : Fin n → Bool) (k : Nat) :
    (∀ r : Fin n,
      applyVecWord (fillWord v k) v r = if r.val < k then v r else true) ∧
    (fillWord v k).length + suffixWeight v k = n - k := by
  unfold fillWord suffixWeight
  split
  · rename_i hlt
    have ⟨ih_app, ih_len⟩ := fillWord_spec v (k + 1)
    have hnext_true :
        (if h : k + 1 < n then applyVecWord (fillWord v (k + 1)) v ⟨k + 1, h⟩ else true) = true := by
      split
      · rename_i h1
        rw [ih_app ⟨k + 1, h1⟩]
        simp
      · rfl
    split
    · rename_i hvk
      refine ⟨?_, ?_⟩
      · intro r
        rw [ih_app r]
        by_cases hr : r.val = k
        · have heq : r = ⟨k, hlt⟩ := Fin.ext hr
          subst heq; simp [hvk]
        · have hiff : r.val < k + 1 ↔ r.val < k := by omega
          simp [hiff]
      · dsimp; omega
    · rename_i hvk
      have hvk_f : v ⟨k, hlt⟩ = false := by cases hv : v ⟨k, hlt⟩ <;> simp_all
      refine ⟨?_, ?_⟩
      · intro r
        simp only [applyVecWord, stepVec]
        split
        · rename_i hr
          have heq : r = ⟨k, hlt⟩ := Fin.ext hr
          subst heq
          rw [ih_app ⟨k, hlt⟩]
          simp [hvk_f, hnext_true]
        · rename_i hr
          rw [ih_app r]
          have hiff : r.val < k + 1 ↔ r.val < k := by omega
          simp [hiff]
      · simp only [List.length_cons]
        omega
  · constructor
    · intro r; have : r.val < k := by omega
      simp [applyVecWord, this]
    · simp; omega
termination_by n - k

theorem suffixWeight_shift {m : Nat} (u : Fin (m + 1) → Bool) (t : Nat) :
    suffixWeight u (t + 1) = suffixWeight (fun i : Fin m => u i.succ) t := by
  unfold suffixWeight
  by_cases ht : t < m
  · have ht1 : t + 1 < m + 1 := by omega
    simp only [ht1, ht, ↓reduceDIte]
    have ih := suffixWeight_shift u (t + 1)
    rw [ih]
    rfl
  · have ht1 : ¬t + 1 < m + 1 := by omega
    simp [ht1, ht]
termination_by m - t

theorem suffixWeight_eq_vecWeight : ∀ {n : Nat} (v : Fin n → Bool) (k : Nat),
    (∀ i : Fin n, i.val < k → v i = false) → suffixWeight v k = vecWeight v
  | 0, _, _, _ => by unfold suffixWeight; simp [vecWeight]
  | _ + 1, v, 0, _ => by
    unfold suffixWeight
    simp only [Nat.zero_lt_succ, ↓reduceDIte, vecWeight]
    rw [suffixWeight_shift v 0]
    congr 1
    exact suffixWeight_eq_vecWeight (fun i => v i.succ) 0 (fun _ hi => by omega)
  | _ + 1, v, k + 1, hbef => by
    have h0 : v 0 = false := hbef 0 (by simp)
    rw [suffixWeight_shift v k]
    rw [suffixWeight_eq_vecWeight (fun i => v i.succ) k (fun i hi => hbef i.succ (by simp [Fin.val_succ]; omega))]
    simp [vecWeight, h0]

theorem clearWord_spec {n : Nat} (v : Fin n → Bool) (k : Nat)
    (hall : ∀ r : Fin n, k ≤ r.val → v r = true) :
    ∀ r : Fin n, applyVecWord (clearWord k) v r = if r.val < k then v r else false := by
  unfold clearWord
  split
  · rename_i hlt
    simp only [applyVecWord_append, applyVecWord]
    have hvk : v ⟨k, hlt⟩ = true := hall ⟨k, hlt⟩ (Nat.le_refl k)
    have hnext : (if h : k + 1 < n then v ⟨k + 1, h⟩ else true) = true := by
      split
      · rename_i h1; exact hall ⟨k + 1, h1⟩ (by simp)
      · rfl
    let v1 := stepVec v ⟨k, hlt⟩
    have hv1_rest : ∀ r : Fin n, k + 1 ≤ r.val → v1 r = true := by
      intro r hr
      have hne : r.val ≠ k := by omega
      simp [v1, stepVec, hne, hall r (by omega)]
    intro r
    rw [clearWord_spec v1 (k + 1) hv1_rest r]
    by_cases hr : r.val < k
    · have hlt1 : r.val < k + 1 := by omega
      have hne : r.val ≠ k := by omega
      simp [hr, hlt1, v1, stepVec, hne]
    · by_cases hreq : r.val = k
      · have hlt1 : r.val < k + 1 := by omega
        have heq_r : r = ⟨k, hlt⟩ := Fin.ext hreq
        subst heq_r
        simp [hlt1, v1, stepVec, hvk, hnext]
      · have hge1 : ¬r.val < k + 1 := by omega
        simp [hr, hge1]
  · intro r
    have : r.val < k := by omega
    simp [applyVecWord, this]
termination_by n - k

/-- **Exact constructive elimination theorem (all `n`):**
    For every `v : Fin n → Bool`, there exists a word of length EXACTLY `cosetDist v`
    that clears `v` to the zero vector. -/
theorem cosetDist_upper_bound {n : Nat} (v : Fin n → Bool) :
    ∃ w : List (Fin n),
      w.length = cosetDist v ∧ applyVecWord w v = (fun _ => false) := by
  by_cases hv0 : firstOne v = n
  · refine ⟨[], ?_, ?_⟩
    · simp [cosetDist, hv0]
    · funext r; exact (firstOne_eq_n_iff v).mp hv0 r
  · let f := firstOne v
    let w1 := fillWord v f
    let w2 := clearWord (n := n) f
    refine ⟨w2 ++ w1, ?_, ?_⟩
    · have ⟨_, hlen1⟩ := fillWord_spec v f
      have hcnt : suffixWeight v f = vecWeight v :=
        suffixWeight_eq_vecWeight v f (fun i hi => before_firstOne_false v i hi)
      have hlen2 : w2.length = n - f := clearWord_length f
      have hle_wt : vecWeight v ≤ n - f := vecWeight_le_tail v
      simp only [List.length_append, cosetDist, hv0, ↓reduceIte]
      have h1 : w1.length + vecWeight v = n - f := by rw [← hcnt]; exact hlen1
      omega
    · rw [applyVecWord_append]
      have ⟨hfill, _⟩ := fillWord_spec v f
      have hall : ∀ r : Fin n, f ≤ r.val → applyVecWord w1 v r = true := by
        intro r hr
        rw [hfill r]
        have : ¬r.val < f := by omega
        simp [this]
      funext r
      rw [clearWord_spec (applyVecWord w1 v) f hall r]
      by_cases hr : r.val < f
      · simp only [hr, ↓reduceIte]
        rw [hfill r]
        simp [hr, before_firstOne_false v r hr]
      · simp [hr]

/-- **Sharp diameter bound for left cosets:** `cosetDist v ≤ 2 * n - 1` for all `v : Fin n → Bool`. -/
theorem cosetDist_le_two_n_sub_one {n : Nat} (v : Fin n → Bool) :
    cosetDist v ≤ 2 * n - 1 := by
  by_cases hv0 : firstOne v = n
  · simp [cosetDist, hv0]
  · have hfl : firstOne v < n := by have := firstOne_le v; omega
    have hw_pos : vecWeight v ≥ 1 := by
      have : vecWeight v ≠ 0 := fun h => hv0 ((vecWeight_eq_zero_iff v).mp h)
      omega
    simp only [cosetDist, hv0, ↓reduceIte]
    omega

/-- The bound `2 * n - 1` is tight for all `n ≥ 1`, attained at `e₀`. -/
theorem cosetDist_e0_tight (n : Nat) (hn : n ≥ 1) :
    cosetDist (fun r : Fin n => decide (r.val = 0)) = 2 * n - 1 := by
  let e0 : Fin n := ⟨0, by omega⟩
  have hf : firstOne (fun r : Fin n => decide (r.val = 0)) = 0 := by
    apply firstOne_of_eq_false_before _ e0
    · simp [e0]
    · intro i hi; simp [e0] at hi
  have hw : vecWeight (fun r : Fin n => decide (r.val = 0)) = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [vecWeight, Fin.val_zero, decide_true, ↓reduceIte]
      have hzero : ∀ {k : Nat}, vecWeight (fun (_ : Fin k) => false) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [vecWeight, ih]
      have hrest : (fun i : Fin m => decide (i.succ.val = 0)) = (fun _ => false) := by
        funext i; simp [Fin.val_succ]
      rw [hrest, hzero]
  have hne : (0 : Nat) ≠ n := by omega
  simp [cosetDist, hf, hw, hne]

/-- Embed a word from `U(n, ℤ/2ℤ)` into `U(n + 1, ℤ/2ℤ)`. -/
def embedWord {n : Nat} (w : List (Fin (n - 1))) : List (Fin n) :=
  w.map (fun i => ⟨i.val, by omega⟩)

theorem embedWord_length {n : Nat} (w : List (Fin (n - 1))) :
    (embedWord w).length = w.length := List.length_map _

/-- Top-left `n × n` restriction of a matrix in `Mat (n + 1)`. -/
def topLeft {n : Nat} (A : Mat (n + 1)) : Mat n :=
  fun r c => A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩

/-- Extend a matrix in `Mat n` by placing `1` at `(n, n)` and `0` elsewhere in row/col `n`. -/
def embedMat {n : Nat} (B : Mat n) : Mat (n + 1) :=
  fun r c =>
    if hr : r.val < n then
      if hc : c.val < n then B ⟨r.val, hr⟩ ⟨c.val, hc⟩ else false
    else
      decide (c.val = n)

theorem evalWord_embedWord {n : Nat} (w : List (Fin (n - 1))) :
    evalWord (n := n + 1) (embedWord w) = embedMat (evalWord (n := n) w) := by
  induction w with
  | nil =>
    funext r c
    simp only [embedWord, List.map_nil, evalWord, embedMat, one, Fin.ext_iff]
    split
    · split
      · rfl
      · rename_i hr hc
        simp only [decide_eq_false_iff_not]
        omega
    · rename_i hr
      have hrn : r.val = n := by omega
      simp [hrn, eq_comm]
  | cons i ws ih =>
    funext r c
    simp only [embedWord, List.map_cons, evalWord]
    rw [mul_transvection_left]
    change (if r.val = i.val then
              Bool.xor (evalWord (n := n + 1) (embedWord ws) r c)
                       (evalWord (n := n + 1) (embedWord ws) ⟨i.val + 1, by omega⟩ c)
            else evalWord (n := n + 1) (embedWord ws) r c) =
           embedMat (mul (transvection (n := n) i) (evalWord (n := n) ws)) r c
    rw [ih]
    by_cases hr : r.val < n
    · simp only [embedMat, hr, ↓reduceDIte]
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte]
        rw [mul_transvection_left]
        by_cases hri : r.val = i.val
        · have hlt_i : i.val + 1 < n := by omega
          simp [hri, hlt_i]
        · simp [hri]
      · simp only [hc, ↓reduceDIte]
        by_cases hri : r.val = i.val
        · have hlt_i : i.val + 1 < n := by omega
          simp [hri, hlt_i]
        · simp [hri]
    · have hne : r.val ≠ i.val := by omega
      simp [embedMat, hr, hne]

theorem evalWord_lastCol_eq {n : Nat} (w : List (Fin n)) (A : Mat (n + 1))
    (hA : IsUpperUnitriangular A) :
    (fun r : Fin n => mul (evalWord (n := n + 1) w) A ⟨r.val, by omega⟩ ⟨n, by omega⟩) =
      applyVecWord w (fun r : Fin n => A ⟨r.val, by omega⟩ ⟨n, by omega⟩) := by
  induction w with
  | nil =>
    funext r
    simp [evalWord, one_mul, applyVecWord]
  | cons i ws ih =>
    funext r
    change mul (mul (transvection (n := n + 1) i) (evalWord (n := n + 1) ws)) A
             ⟨r.val, by omega⟩ ⟨n, by omega⟩ =
           stepVec (applyVecWord ws (fun s : Fin n => A ⟨s.val, by omega⟩ ⟨n, by omega⟩)) i r
    rw [mul_assoc, mul_transvection_left]
    simp only [stepVec]
    by_cases hri : r.val = i.val
    · simp only [hri, ↓reduceIte]
      have h1 := congrFun ih ⟨i.val, by omega⟩
      rw [h1]
      by_cases hlt : i.val + 1 < n
      · simp only [hlt, ↓reduceDIte]
        have h2 := congrFun ih ⟨i.val + 1, hlt⟩
        rw [h2]
        congr 1
        exact congrArg (applyVecWord ws (fun r => A ⟨r.val, by omega⟩ ⟨n, by omega⟩))
          (Fin.ext (by dsimp; exact hri.symm))
      · have hlast : i.val + 1 = n := by omega
        simp only [hlt, ↓reduceDIte]
        have hbot : ∀ (u : List (Fin n)),
            mul (evalWord (n := n + 1) u) A ⟨n, by omega⟩ ⟨n, by omega⟩ = true := by
          intro u
          induction u with
          | nil => simp [evalWord, one_mul, hA.1]
          | cons j us ihu =>
            change mul (mul (transvection (n := n + 1) j) (evalWord (n := n + 1) us)) A
                     ⟨n, by omega⟩ ⟨n, by omega⟩ = true
            rw [mul_assoc, mul_transvection_left]
            have hne : n ≠ j.val := by omega
            simp [hne, ihu]
        have heq_idx : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hlast
        rw [heq_idx, hbot ws]
        congr 1
        exact congrArg (applyVecWord ws (fun r => A ⟨r.val, by omega⟩ ⟨n, by omega⟩))
          (Fin.ext (by dsimp; exact hri.symm))
    · simp only [hri, ↓reduceIte]
      exact congrFun ih r

theorem evalWord_upperUnitriangular {n : Nat} (w : List (Fin (n - 1))) :
    IsUpperUnitriangular (evalWord (n := n) w) := by
  induction w with
  | nil => exact isUpperUnitriangular_one
  | cons i ws ih => exact isUpperUnitriangular_mul (isUpperUnitriangular_transvection i) ih

theorem topLeft_upperUnitriangular {n : Nat} {A : Mat (n + 1)}
    (hA : IsUpperUnitriangular A) : IsUpperUnitriangular (topLeft A) :=
  ⟨fun i => hA.1 ⟨i.val, by omega⟩, fun i j h => hA.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ h⟩

/-- **General inductive diameter upper bound (ALL `N ≥ 1`):**
    Every matrix `A ∈ U(N, ℤ/2ℤ)` can be written as a product of at most `(N - 1)^2`
    fundamental root transvections `T_i`.
    (For `N = 8`, this yields `diam(U(8, ℤ/2ℤ)) ≤ 49` — honestly NOT claimed as `< 37`.) -/
theorem diam_upper_bound_sq : ∀ {N : Nat} (A : Mat (N + 1)),
    IsUpperUnitriangular A →
    ∃ w : List (Fin N), w.length ≤ N * N ∧ evalWord (n := N + 1) w = A
  | 0, A, hA => by
    refine ⟨[], by simp, ?_⟩
    funext r c
    have hr : r = 0 := Fin.ext (by omega)
    have hc : c = 0 := Fin.ext (by omega)
    subst hr hc
    simp [evalWord, one, hA.1 0]
  | n + 1, A, hA => by
    let v : Fin (n + 1) → Bool := fun r => A ⟨r.val, by omega⟩ ⟨n + 1, by omega⟩
    obtain ⟨w1, hw1_len, hw1_zero⟩ := cosetDist_upper_bound v
    have hw1_bound : w1.length ≤ 2 * n + 1 := by
      rw [hw1_len]
      have := cosetDist_le_two_n_sub_one v
      omega
    let B : Mat (n + 2) := mul (evalWord (n := n + 2) w1) A
    have hB_uu : IsUpperUnitriangular B :=
      isUpperUnitriangular_mul (evalWord_upperUnitriangular (n := n + 2) w1) hA
    have hB_lastCol : ∀ r : Fin (n + 1), B ⟨r.val, by omega⟩ ⟨n + 1, by omega⟩ = false := by
      intro r
      have h := congrFun (evalWord_lastCol_eq w1 A hA) r
      rw [hw1_zero] at h
      exact h
    have hB_eq_embed : B = embedMat (topLeft B) := by
      funext r c
      simp only [embedMat, topLeft]
      by_cases hr : r.val < n + 1
      · simp only [hr, ↓reduceDIte]
        by_cases hc : c.val < n + 1
        · simp [hc]
        · have hc_val : c.val = n + 1 := by omega
          have hc_eq : c = ⟨n + 1, by omega⟩ := Fin.ext hc_val
          rw [hc_eq]
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          exact hB_lastCol ⟨r.val, hr⟩
      · have hr_val : r.val = n + 1 := by omega
        have hr_eq : r = ⟨n + 1, by omega⟩ := Fin.ext hr_val
        rw [hr_eq]
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        by_cases hc : c.val = n + 1
        · have hc_eq : c = ⟨n + 1, by omega⟩ := Fin.ext hc
          rw [hc_eq]
          simp [hB_uu.1]
        · have hlt : c.val < n + 1 := by omega
          simp [hc, hB_uu.2 ⟨n + 1, by omega⟩ ⟨c.val, by omega⟩ hlt]
    obtain ⟨w2, hw2_len, hw2_eq⟩ := diam_upper_bound_sq (topLeft B) (topLeft_upperUnitriangular hB_uu)
    refine ⟨w1.reverse ++ embedWord (n := n + 1) w2, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse, embedWord_length]
      calc w1.length + w2.length
          ≤ (2 * n + 1) + n * n := Nat.add_le_add hw1_bound hw2_len
        _ = (n + 1) * (n + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
          omega
    · rw [evalWord_append (n := n + 2), evalWord_embedWord (n := n + 1), hw2_eq, ← hB_eq_embed]
      change mul (evalWord (n := n + 2) w1.reverse) (mul (evalWord (n := n + 2) w1) A) = A
      rw [← mul_assoc]
      have hinv : mul (evalWord (n := n + 2) w1.reverse) (evalWord (n := n + 2) w1) = one := by
        simpa using evalWord_reverse_cancel (n := n + 2) w1.reverse
      rw [hinv, one_mul]

/-- Explicit `N = 8` specialization of the inductive upper bound (`diam(U(8, ℤ/2ℤ)) ≤ 49`). -/
theorem U8_inductive_upper_bound (A : Mat 8) (hA : IsUpperUnitriangular A) :
    ∃ w : List (Fin 7), w.length ≤ 49 ∧ evalWord (n := 8) w = A :=
  diam_upper_bound_sq (N := 7) A hA

/-! ## 5. Arithmetic Verification of OEIS `A136184(8)` vs `34` -/

/-- Hasler's closed-form formula for `A136184(n)` evaluated at `n = 8`. -/
def A136184_hasler (n : Nat) : Nat :=
  (((n + 48) * n - 168) * n + 424) / 72

theorem A136184_at_8 : A136184_hasler 8 = 37 := rfl

theorem disproof_gap_at_8 : 34 ≠ A136184_hasler 8 := by decide

end CayleyPyU8
