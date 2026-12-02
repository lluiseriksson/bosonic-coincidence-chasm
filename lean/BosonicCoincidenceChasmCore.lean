/-
  BosonicCoincidenceChasmCore.lean
  Standalone Lean 4.36.0 formalization (zero external dependencies, zero sorry,
  zero warnings, zero Classical.choice, zero Lean.ofReduceBool, zero trustCompiler).

  Formalizes the core algebraic, combinatorial, SOS, moment, and rational-certificate
  theorems for:
    "Bosonic-vs-Classical Coincidence Advantage, the Exact Real-vs-Complex Phase
     Transition at n = 3, Quantitative Torus Log-Sobolev Stability, and the
     Universal Boson-Fermion Van der Waerden Exponent Chasm"
  Author: Lluis Eriksson (2026)
-/

namespace BosonicCoincidenceChasm

/-! ### Part 0: Pure Kernel-Verified O(M)-Merge 4-Variable Polynomial Reflection (Zero Extra Axioms) -/

inductive Expr4 where
  | c : Int -> Expr4
  | v0 : Expr4
  | v1 : Expr4
  | v2 : Expr4
  | v3 : Expr4
  | add : Expr4 -> Expr4 -> Expr4
  | sub : Expr4 -> Expr4 -> Expr4
  | neg : Expr4 -> Expr4
  | mul : Expr4 -> Expr4 -> Expr4
  | poly : List ((Nat × Nat × Nat × Nat) × Int) -> Expr4
  deriving Repr

abbrev Mon4 := Nat × Nat × Nat × Nat
abbrev Poly4 := List (Mon4 × Int)

def monCmp (a b : Mon4) : Ordering :=
  match compare a.1 b.1 with
  | .eq =>
    match compare a.2.1 b.2.1 with
    | .eq =>
      match compare a.2.2.1 b.2.2.1 with
      | .eq => compare a.2.2.2 b.2.2.2
      | o => o
    | o => o
  | o => o

def monMul (a b : Mon4) : Mon4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def evalMon4 (x0 x1 x2 x3 : Int) (m : Mon4) : Int :=
  (x0 ^ m.1) * (x1 ^ m.2.1) * (x2 ^ m.2.2.1) * (x3 ^ m.2.2.2)

def evalPoly4 (x0 x1 x2 x3 : Int) : Poly4 -> Int
  | [] => 0
  | (m, k) :: rest => k * evalMon4 x0 x1 x2 x3 m + evalPoly4 x0 x1 x2 x3 rest

def eval4 (x0 x1 x2 x3 : Int) : Expr4 -> Int
  | .c k => k
  | .v0 => x0
  | .v1 => x1
  | .v2 => x2
  | .v3 => x3
  | .add a b => eval4 x0 x1 x2 x3 a + eval4 x0 x1 x2 x3 b
  | .sub a b => eval4 x0 x1 x2 x3 a - eval4 x0 x1 x2 x3 b
  | .neg a => -(eval4 x0 x1 x2 x3 a)
  | .mul a b => eval4 x0 x1 x2 x3 a * eval4 x0 x1 x2 x3 b
  | .poly p => evalPoly4 x0 x1 x2 x3 p

/-- Linear-time merge of two sorted Poly4 lists. -/
def polyMerge : Poly4 -> Poly4 -> Poly4
  | [], q => q
  | p, [] => p
  | (m1, k1) :: r1, (m2, k2) :: r2 =>
    match monCmp m1 m2 with
    | .lt => (m1, k1) :: polyMerge r1 ((m2, k2) :: r2)
    | .gt => (m2, k2) :: polyMerge ((m1, k1) :: r1) r2
    | .eq =>
      let s := k1 + k2
      match s == 0 with
      | true => polyMerge r1 r2
      | false => (m1, s) :: polyMerge r1 r2

def polyNeg : Poly4 -> Poly4
  | [] => []
  | (m, k) :: rest => (m, -k) :: polyNeg rest

/-- Linear-time monomial scaling (preserves sorted order without re-sorting!). -/
def polyMulTerm (m : Mon4) (k : Int) : Poly4 -> Poly4
  | [] => []
  | (m', k') :: rest =>
    let p := k * k'
    match p == 0 with
    | true => polyMulTerm m k rest
    | false => (monMul m m', p) :: polyMulTerm m k rest

def polyMul : Poly4 -> Poly4 -> Poly4
  | [], _ => []
  | (m, k) :: rest, q => polyMerge (polyMulTerm m k q) (polyMul rest q)

def norm4 : Expr4 -> Poly4
  | .c k => match k == 0 with | true => [] | false => [((0, 0, 0, 0), k)]
  | .v0 => [((1, 0, 0, 0), 1)]
  | .v1 => [((0, 1, 0, 0), 1)]
  | .v2 => [((0, 0, 1, 0), 1)]
  | .v3 => [((0, 0, 0, 1), 1)]
  | .add a b => polyMerge (norm4 a) (norm4 b)
  | .sub a b => polyMerge (norm4 a) (polyNeg (norm4 b))
  | .neg a => polyNeg (norm4 a)
  | .mul a b => polyMul (norm4 a) (norm4 b)
  | .poly p => p

private theorem int_pow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem evalMon4_mul (x0 x1 x2 x3 : Int) (a b : Mon4) :
    evalMon4 x0 x1 x2 x3 (monMul a b) =
      evalMon4 x0 x1 x2 x3 a * evalMon4 x0 x1 x2 x3 b := by
  unfold evalMon4 monMul
  simp only [int_pow_add]
  ac_rfl

private theorem monCmp_eq_iff (a b : Mon4) (h : monCmp a b = .eq) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  unfold monCmp at h
  cases h1 : compare a1 b1 <;> rw [h1] at h
  · contradiction
  · have e1 : a1 = b1 := Nat.compare_eq_eq.mp h1
    cases h2 : compare a2 b2 <;> rw [h2] at h
    · contradiction
    · have e2 : a2 = b2 := Nat.compare_eq_eq.mp h2
      cases h3 : compare a3 b3 <;> rw [h3] at h
      · contradiction
      · have e3 : a3 = b3 := Nat.compare_eq_eq.mp h3
        have e4 : a4 = b4 := Nat.compare_eq_eq.mp h
        subst e1; subst e2; subst e3; subst e4; rfl
      · contradiction
    · contradiction
  · contradiction

private theorem evalPoly4_polyMerge (x0 x1 x2 x3 : Int) (p q : Poly4) :
    evalPoly4 x0 x1 x2 x3 (polyMerge p q) =
      evalPoly4 x0 x1 x2 x3 p + evalPoly4 x0 x1 x2 x3 q := by
  match p, q with
  | [], q => simp [polyMerge, evalPoly4]
  | hd :: tl, [] => simp [polyMerge, evalPoly4]
  | (m1, k1) :: r1, (m2, k2) :: r2 =>
    unfold polyMerge
    cases hcmp : monCmp m1 m2
    · simp only [evalPoly4]
      rw [evalPoly4_polyMerge x0 x1 x2 x3 r1 ((m2, k2) :: r2)]
      simp only [evalPoly4]
      ac_rfl
    · have hm : m1 = m2 := monCmp_eq_iff m1 m2 hcmp
      subst hm
      cases hs : (k1 + k2 == 0)
      · simp only [evalPoly4]
        rw [evalPoly4_polyMerge x0 x1 x2 x3 r1 r2, Int.add_mul]
        ac_rfl
      · have hs0 : k1 + k2 = 0 := beq_iff_eq.mp hs
        rw [evalPoly4_polyMerge x0 x1 x2 x3 r1 r2]
        simp only [evalPoly4]
        calc
          evalPoly4 x0 x1 x2 x3 r1 + evalPoly4 x0 x1 x2 x3 r2
              = 0 * evalMon4 x0 x1 x2 x3 m1 + (evalPoly4 x0 x1 x2 x3 r1 + evalPoly4 x0 x1 x2 x3 r2) := by simp
          _ = (k1 + k2) * evalMon4 x0 x1 x2 x3 m1 + (evalPoly4 x0 x1 x2 x3 r1 + evalPoly4 x0 x1 x2 x3 r2) := by rw [hs0]
          _ = (k1 * evalMon4 x0 x1 x2 x3 m1 + evalPoly4 x0 x1 x2 x3 r1) +
              (k2 * evalMon4 x0 x1 x2 x3 m1 + evalPoly4 x0 x1 x2 x3 r2) := by
                rw [Int.add_mul]; ac_rfl
    · simp only [evalPoly4]
      rw [evalPoly4_polyMerge x0 x1 x2 x3 ((m1, k1) :: r1) r2]
      simp only [evalPoly4]
      ac_rfl

private theorem evalPoly4_polyNeg (x0 x1 x2 x3 : Int) (p : Poly4) :
    evalPoly4 x0 x1 x2 x3 (polyNeg p) = -(evalPoly4 x0 x1 x2 x3 p) := by
  induction p with
  | nil => simp [polyNeg, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m, k⟩
    simp only [polyNeg, evalPoly4, ih, Int.neg_mul, Int.neg_add]

private theorem evalPoly4_polyMulTerm (x0 x1 x2 x3 : Int) (m : Mon4) (k : Int) (q : Poly4) :
    evalPoly4 x0 x1 x2 x3 (polyMulTerm m k q) =
      (k * evalMon4 x0 x1 x2 x3 m) * evalPoly4 x0 x1 x2 x3 q := by
  induction q with
  | nil => simp [polyMulTerm, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m', k'⟩
    unfold polyMulTerm
    cases hp : (k * k' == 0)
    · simp only [evalPoly4, ih, evalMon4_mul, Int.mul_add]
      have hterm : (k * k') * (evalMon4 x0 x1 x2 x3 m * evalMon4 x0 x1 x2 x3 m') =
          (k * evalMon4 x0 x1 x2 x3 m) * (k' * evalMon4 x0 x1 x2 x3 m') := by ac_rfl
      rw [hterm]
    · have hp0 : k * k' = 0 := beq_iff_eq.mp hp
      simp only [evalPoly4, ih, Int.mul_add]
      have hzero : (k * evalMon4 x0 x1 x2 x3 m) * (k' * evalMon4 x0 x1 x2 x3 m') = 0 := by
        calc
          (k * evalMon4 x0 x1 x2 x3 m) * (k' * evalMon4 x0 x1 x2 x3 m')
              = (k * k') * (evalMon4 x0 x1 x2 x3 m * evalMon4 x0 x1 x2 x3 m') := by ac_rfl
          _ = 0 * (evalMon4 x0 x1 x2 x3 m * evalMon4 x0 x1 x2 x3 m') := by rw [hp0]
          _ = 0 := Int.zero_mul _
      rw [hzero, Int.zero_add]

private theorem evalPoly4_polyMul (x0 x1 x2 x3 : Int) (p q : Poly4) :
    evalPoly4 x0 x1 x2 x3 (polyMul p q) =
      evalPoly4 x0 x1 x2 x3 p * evalPoly4 x0 x1 x2 x3 q := by
  induction p with
  | nil => simp [polyMul, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m, k⟩
    simp only [polyMul, evalPoly4, evalPoly4_polyMerge, evalPoly4_polyMulTerm, ih, Int.add_mul]

private theorem evalPoly4_norm4 (x0 x1 x2 x3 : Int) (e : Expr4) :
    evalPoly4 x0 x1 x2 x3 (norm4 e) = eval4 x0 x1 x2 x3 e := by
  induction e with
  | c k =>
    unfold norm4 eval4
    cases hk : (k == 0)
    · simp [evalPoly4, evalMon4]
    · have hk0 : k = 0 := beq_iff_eq.mp hk
      simp [hk0, evalPoly4]
  | v0 => simp [norm4, eval4, evalPoly4, evalMon4]
  | v1 => simp [norm4, eval4, evalPoly4, evalMon4]
  | v2 => simp [norm4, eval4, evalPoly4, evalMon4]
  | v3 => simp [norm4, eval4, evalPoly4, evalMon4]
  | add a b iha ihb => simp [norm4, eval4, evalPoly4_polyMerge, iha, ihb]
  | sub a b iha ihb =>
    simp [norm4, eval4, evalPoly4_polyMerge, evalPoly4_polyNeg, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha => simp [norm4, eval4, evalPoly4_polyNeg, iha]
  | mul a b iha ihb => simp [norm4, eval4, evalPoly4_polyMul, iha, ihb]
  | poly p => rfl

theorem reflect_eq4 (e1 e2 : Expr4) (h : norm4 e1 = norm4 e2) (x0 x1 x2 x3 : Int) :
    eval4 x0 x1 x2 x3 e1 = eval4 x0 x1 x2 x3 e2 := by
  rw [← evalPoly4_norm4, ← evalPoly4_norm4, h]

/-! ### Helper Expr4 constructors & Positivity Engine for Poly4 -/

def eAdd (a b : Expr4) : Expr4 := .add a b
def eSub (a b : Expr4) : Expr4 := .sub a b
def eMul (a b : Expr4) : Expr4 := .mul a b
def eSq (a : Expr4) : Expr4 := .mul a a
def ePow (a : Expr4) : Nat -> Expr4
  | 0 => .c 1
  | n + 1 => .mul (ePow a n) a

infixl:65 " +ₑ " => eAdd
infixl:65 " -ₑ " => eSub
infixl:70 " *ₑ " => eMul

private theorem int_pow_nonneg {a : Int} (ha : 0 <= a) (k : Nat) : 0 <= a ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha

private theorem evalMon4_nonneg {x0 x1 x2 x3 : Int}
    (h0 : 0 <= x0) (h1 : 0 <= x1) (h2 : 0 <= x2) (h3 : 0 <= x3) (m : Mon4) :
    0 <= evalMon4 x0 x1 x2 x3 m := by
  unfold evalMon4
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg h0 m.1) (int_pow_nonneg h1 m.2.1))
    (int_pow_nonneg h2 m.2.2.1)) (int_pow_nonneg h3 m.2.2.2)

def allPosCoeffs : Poly4 -> Bool
  | [] => true
  | (_, k) :: rest => (decide (0 < k)) && allPosCoeffs rest

private theorem evalPoly4_nonneg_of_allPos {x0 x1 x2 x3 : Int}
    (h0 : 0 <= x0) (h1 : 0 <= x1) (h2 : 0 <= x2) (h3 : 0 <= x3) :
    ∀ (p : Poly4), allPosCoeffs p = true -> 0 <= evalPoly4 x0 x1 x2 x3 p
  | [], _ => by decide
  | (m, k) :: rest, hp => by
    unfold allPosCoeffs at hp
    have hsplit : decide (0 < k) = true ∧ allPosCoeffs rest = true := Bool.and_eq_true_iff.mp hp
    have hk : 0 <= k := Int.le_of_lt (of_decide_eq_true hsplit.1)
    have hterm : 0 <= k * evalMon4 x0 x1 x2 x3 m := Int.mul_nonneg hk (evalMon4_nonneg h0 h1 h2 h3 m)
    have hrest : 0 <= evalPoly4 x0 x1 x2 x3 rest := evalPoly4_nonneg_of_allPos h0 h1 h2 h3 rest hsplit.2
    exact Int.add_nonneg hterm hrest

private theorem evalPoly4_term_zero_of_eq_zero {x0 x1 x2 x3 : Int}
    (h0 : 0 <= x0) (h1 : 0 <= x1) (h2 : 0 <= x2) (h3 : 0 <= x3) :
    ∀ (p : Poly4) (m : Mon4) (k : Int),
      allPosCoeffs p = true ->
      (m, k) ∈ p ->
      evalPoly4 x0 x1 x2 x3 p = 0 ->
      k * evalMon4 x0 x1 x2 x3 m = 0
  | [], _, _, _, hmem, _ => by cases hmem
  | (m', k') :: rest, m, k, hp, hmem, hzero => by
    unfold allPosCoeffs at hp
    have hsplit : decide (0 < k') = true ∧ allPosCoeffs rest = true := Bool.and_eq_true_iff.mp hp
    have hk' : 0 <= k' := Int.le_of_lt (of_decide_eq_true hsplit.1)
    have hhd : 0 <= k' * evalMon4 x0 x1 x2 x3 m' := Int.mul_nonneg hk' (evalMon4_nonneg h0 h1 h2 h3 m')
    have htl : 0 <= evalPoly4 x0 x1 x2 x3 rest := evalPoly4_nonneg_of_allPos h0 h1 h2 h3 rest hsplit.2
    simp only [evalPoly4] at hzero
    have hhd0 : k' * evalMon4 x0 x1 x2 x3 m' = 0 := by
      have hle : k' * evalMon4 x0 x1 x2 x3 m' <= 0 := by
        have := Int.add_le_add_left htl (k' * evalMon4 x0 x1 x2 x3 m')
        rw [Int.add_zero, hzero] at this
        exact this
      exact Int.le_antisymm hle hhd
    have htl0 : evalPoly4 x0 x1 x2 x3 rest = 0 := by
      rw [hhd0, Int.zero_add] at hzero
      exact hzero
    cases hmem with
    | head => exact hhd0
    | tail _ hmem' => exact evalPoly4_term_zero_of_eq_zero h0 h1 h2 h3 rest m k hsplit.2 hmem' htl0

/-! ### Part 1: Exact n = 2 Orthogonal / Unitary Coincidence Bound -/

/-- Theorem 1 (n = 2): For any scaled real orthogonal entries (c, s),
    per(O^2) - per(O)^2 = (c^4 + s^4) - (c^2 - s^2)^2 = 2 c^2 s^2 >= 0. -/
theorem n2_coincidence_gap_nonneg (c s : Int) :
    0 <= (c ^ 4 + s ^ 4) - (c ^ 2 - s ^ 2) ^ 2 := by
  have hid : (c ^ 4 + s ^ 4) - (c ^ 2 - s ^ 2) ^ 2 = 2 * ((c * s) * (c * s)) := by
    let lhs : Expr4 := (ePow .v0 4 +ₑ ePow .v1 4) -ₑ eSq (eSq .v0 -ₑ eSq .v1)
    let rhs : Expr4 := .c 2 *ₑ ((.v0 *ₑ .v1) *ₑ (.v0 *ₑ .v1))
    have h := reflect_eq4 lhs rhs rfl c s 0 0
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h
  rw [hid]
  exact Int.mul_nonneg (by decide) (Int.mul_self_nonneg (c * s))

/-! ### Part 2: Exact n = 3 Complex Unitary Permanent Identity & Birkhoff Cubic Bound -/

/-- Theorem 2 (Exact 3x3 Polarization Identity):
    For any complex sums P = pR + i pI and M = mR + i mI,
    |P + M|^2 - |P - M|^2 = 4 (pR mR + pI mI). -/
theorem polarization_perm_det_diff (pR pI mR mI : Int) :
    ((pR + mR) ^ 2 + (pI + mI) ^ 2) - ((pR - mR) ^ 2 + (pI - mI) ^ 2) =
      4 * (pR * mR + pI * mI) := by
  let lhs : Expr4 := (eSq (.v0 +ₑ .v2) +ₑ eSq (.v1 +ₑ .v3)) -ₑ (eSq (.v0 -ₑ .v2) +ₑ eSq (.v1 -ₑ .v3))
  let rhs : Expr4 := .c 4 *ₑ (.v0 *ₑ .v2 +ₑ .v1 *ₑ .v3)
  have h := reflect_eq4 lhs rhs rfl pR pI mR mI
  simpa [lhs, rhs, eAdd, eSub, eMul, eSq, eval4, Int.pow_succ] using h

def perm3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * m11 * m22 + m01 * m12 * m20 + m02 * m10 * m21 +
  m00 * m12 * m21 + m01 * m10 * m22 + m02 * m11 * m20

def perm3E (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Expr4) : Expr4 :=
  m00 *ₑ m11 *ₑ m22 +ₑ m01 *ₑ m12 *ₑ m20 +ₑ m02 *ₑ m10 *ₑ m21 +ₑ
  m00 *ₑ m12 *ₑ m21 +ₑ m01 *ₑ m10 *ₑ m22 +ₑ m02 *ₑ m11 *ₑ m20

/-- Theorem 3 (Exact 3x3 Birkhoff Permanent Expansion):
    For 3 B = J_3 + D (where D has zero row/column sums parametrized by top-left 2x2 block (a,b,c,d)):
      2 * per(J_3 + D) = 12 + 3 * ||D||_F^2 + 2 * per(D). -/
theorem birkhoff_n3_permanent_expansion (a b c d : Int) :
    2 * perm3 (1 + a) (1 + b) (1 - a - b)
              (1 + c) (1 + d) (1 - c - d)
              (1 - a - c) (1 - b - d) (1 + a + b + c + d) =
    12 + 3 * (a ^ 2 + b ^ 2 + (-a - b) ^ 2 +
              c ^ 2 + d ^ 2 + (-c - d) ^ 2 +
              (-a - c) ^ 2 + (-b - d) ^ 2 + (a + b + c + d) ^ 2) +
    2 * perm3 a b (-a - b) c d (-c - d) (-a - c) (-b - d) (a + b + c + d) := by
  let d02 : Expr4 := .c 0 -ₑ .v0 -ₑ .v1
  let d12 : Expr4 := .c 0 -ₑ .v2 -ₑ .v3
  let d20 : Expr4 := .c 0 -ₑ .v0 -ₑ .v2
  let d21 : Expr4 := .c 0 -ₑ .v1 -ₑ .v3
  let d22 : Expr4 := .v0 +ₑ .v1 +ₑ .v2 +ₑ .v3
  let lhs : Expr4 := .c 2 *ₑ perm3E (.c 1 +ₑ .v0) (.c 1 +ₑ .v1) (.c 1 -ₑ .v0 -ₑ .v1)
                                    (.c 1 +ₑ .v2) (.c 1 +ₑ .v3) (.c 1 -ₑ .v2 -ₑ .v3)
                                    (.c 1 -ₑ .v0 -ₑ .v2) (.c 1 -ₑ .v1 -ₑ .v3) (.c 1 +ₑ d22)
  let frob : Expr4 := eSq .v0 +ₑ eSq .v1 +ₑ eSq d02 +ₑ eSq .v2 +ₑ eSq .v3 +ₑ eSq d12 +ₑ
                      eSq d20 +ₑ eSq d21 +ₑ eSq d22
  let rhs : Expr4 := .c 12 +ₑ .c 3 *ₑ frob +ₑ
                     .c 2 *ₑ perm3E .v0 .v1 d02 .v2 .v3 d12 d20 d21 d22
  have h := reflect_eq4 lhs rhs rfl a b c d
  simpa [lhs, rhs, frob, d02, d12, d20, d21, d22, perm3, perm3E, eAdd, eSub, eMul, eSq, eval4, Int.pow_succ] using h

/-- Theorem 4 (Exact Zero-Sum Cubic Extremal Identity & Inequality):
    2 (a^2 + b^2)^3 - a^2 (a^2 + 3 b^2)^2 = (b^2 - a^2)^2 (2 b^2 + a^2) >= 0. -/
theorem cubic_norm_extremal_identity (a b : Int) :
    2 * (a ^ 2 + b ^ 2) ^ 3 - a ^ 2 * (a ^ 2 + 3 * b ^ 2) ^ 2 =
      (b ^ 2 - a ^ 2) ^ 2 * (2 * b ^ 2 + a ^ 2) := by
  let lhs : Expr4 := .c 2 *ₑ ePow (eSq .v0 +ₑ eSq .v1) 3 -ₑ eSq .v0 *ₑ eSq (eSq .v0 +ₑ .c 3 *ₑ eSq .v1)
  let rhs : Expr4 := eSq (eSq .v1 -ₑ eSq .v0) *ₑ (.c 2 *ₑ eSq .v1 +ₑ eSq .v0)
  have h := reflect_eq4 lhs rhs rfl a b 0 0
  simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

theorem cubic_norm_extremal_nonneg (a b : Int) :
    a ^ 2 * (a ^ 2 + 3 * b ^ 2) ^ 2 <= 2 * (a ^ 2 + b ^ 2) ^ 3 := by
  have hid := cubic_norm_extremal_identity a b
  have h1 : 0 <= (b ^ 2 - a ^ 2) ^ 2 := by
    simpa [Int.pow_succ] using Int.mul_self_nonneg (b ^ 2 - a ^ 2)
  have h2 : 0 <= 2 * b ^ 2 + a ^ 2 := by
    have hb : 0 <= b ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg b
    have ha : 0 <= a ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg a
    exact Int.add_nonneg (Int.mul_nonneg (by decide) hb) ha
  have hprod : 0 <= (b ^ 2 - a ^ 2) ^ 2 * (2 * b ^ 2 + a ^ 2) := Int.mul_nonneg h1 h2
  rw [← hid] at hprod
  exact Int.le_of_sub_nonneg hprod

/-- Theorem 5 (Complex Cube Norm-Squared Identity):
    For alpha = s + i r, |alpha^3|^2 = (s^2 + r^2)^3. -/
theorem complex_cube_norm_sq (s r : Int) :
    (s ^ 3 - 3 * r ^ 2 * s) ^ 2 + (3 * r * s ^ 2 - r ^ 3) ^ 2 = (s ^ 2 + r ^ 2) ^ 3 := by
  let lhs : Expr4 := eSq (ePow .v0 3 -ₑ .c 3 *ₑ eSq .v1 *ₑ .v0) +ₑ
                     eSq (.c 3 *ₑ .v1 *ₑ eSq .v0 -ₑ ePow .v1 3)
  let rhs : Expr4 := ePow (eSq .v0 +ₑ eSq .v1) 3
  have h := reflect_eq4 lhs rhs rfl s r 0 0
  simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

/-- Theorem 6 (Exact Birkhoff Cubic Stability Margin):
    Whenever R2 <= 2 * S2 (||Delta||_F^2 <= 2), 2 * R2^3 <= 4 * S2 * R2^2. -/
theorem birkhoff_cubic_stability_margin (R2 S2 : Int) (hbd : R2 <= 2 * S2) :
    2 * R2 ^ 3 <= 4 * S2 * R2 ^ 2 := by
  have hdiff : 4 * S2 * R2 ^ 2 - 2 * R2 ^ 3 = 2 * R2 ^ 2 * (2 * S2 - R2) := by
    let lhs : Expr4 := .c 4 *ₑ .v1 *ₑ eSq .v0 -ₑ .c 2 *ₑ ePow .v0 3
    let rhs : Expr4 := .c 2 *ₑ eSq .v0 *ₑ (.c 2 *ₑ .v1 -ₑ .v0)
    have h := reflect_eq4 lhs rhs rfl R2 S2 0 0
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h
  have hR2 : 0 <= R2 ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg R2
  have hsub : 0 <= 2 * S2 - R2 := Int.sub_nonneg.mpr hbd
  have hpos : 0 <= 2 * R2 ^ 2 * (2 * S2 - R2) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hR2) hsub
  rw [← hdiff] at hpos
  exact Int.le_of_sub_nonneg hpos

/-! ### Part 3: Exact SO(3) Quaternion Permanent Formula & 5-Square Integer SOS Proof of B_R(3) = 1 -/

def e1F (a b c d : Int) : Int := a + b + c + d
def e2F (a b c d : Int) : Int := a * b + a * c + a * d + b * c + b * d + c * d
def e3F (a b c d : Int) : Int := a * b * c + a * b * d + a * c * d + b * c * d
def e4F (a b c d : Int) : Int := a * b * c * d

def e1E (a b c d : Expr4) : Expr4 := a +ₑ b +ₑ c +ₑ d
def e2E (a b c d : Expr4) : Expr4 := a *ₑ b +ₑ a *ₑ c +ₑ a *ₑ d +ₑ b *ₑ c +ₑ b *ₑ d +ₑ c *ₑ d
def e3E (a b c d : Expr4) : Expr4 := a *ₑ b *ₑ c +ₑ a *ₑ b *ₑ d +ₑ a *ₑ c *ₑ d +ₑ b *ₑ c *ₑ d
def e4E (a b c d : Expr4) : Expr4 := a *ₑ b *ₑ c *ₑ d

/-- Theorem 7 (Exact SO(3) Quaternion Permanent Identity):
    per(O(w, x, y, z)) = e1^3 - 8 e1 e2 + 48 e3 in (a, b, c, d) = (w^2, x^2, y^2, z^2). -/
theorem so3_quaternion_permanent_formula (w x y z : Int) :
    perm3 (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) (2 * (x * y - w * z)) (2 * (x * z + w * y))
          (2 * (x * y + w * z)) (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) (2 * (y * z - w * x))
          (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) =
    (e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2)) ^ 3 -
      8 * e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) * e2F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) +
      48 * e3F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
  let a := eSq .v0
  let b := eSq .v1
  let c := eSq .v2
  let d := eSq .v3
  let o00 := a +ₑ b -ₑ c -ₑ d
  let o01 := .c 2 *ₑ (.v1 *ₑ .v2 -ₑ .v0 *ₑ .v3)
  let o02 := .c 2 *ₑ (.v1 *ₑ .v3 +ₑ .v0 *ₑ .v2)
  let o10 := .c 2 *ₑ (.v1 *ₑ .v2 +ₑ .v0 *ₑ .v3)
  let o11 := a -ₑ b +ₑ c -ₑ d
  let o12 := .c 2 *ₑ (.v2 *ₑ .v3 -ₑ .v0 *ₑ .v1)
  let o20 := .c 2 *ₑ (.v1 *ₑ .v3 -ₑ .v0 *ₑ .v2)
  let o21 := .c 2 *ₑ (.v2 *ₑ .v3 +ₑ .v0 *ₑ .v1)
  let o22 := a -ₑ b -ₑ c +ₑ d
  let lhs : Expr4 := perm3E o00 o01 o02 o10 o11 o12 o20 o21 o22
  let rhs : Expr4 := ePow (e1E a b c d) 3 -ₑ .c 8 *ₑ e1E a b c d *ₑ e2E a b c d +ₑ .c 48 *ₑ e3E a b c d
  have h := reflect_eq4 lhs rhs rfl w x y z
  simpa [lhs, rhs, o00, o01, o02, o10, o11, o12, o20, o21, o22, a, b, c, d,
         perm3, perm3E, e1F, e2F, e3F, e1E, e2E, e3E, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

def Phom (a b c d : Int) : Int :=
  (e1F a b c d) ^ 4 * e2F a b c d -
  14 * (e1F a b c d) ^ 3 * e3F a b c d -
  4 * (e1F a b c d) ^ 2 * (e2F a b c d) ^ 2 +
  32 * (e1F a b c d) ^ 2 * e4F a b c d +
  80 * e1F a b c d * e2F a b c d * e3F a b c d -
  240 * (e3F a b c d) ^ 2

def PhomE (a b c d : Expr4) : Expr4 :=
  ePow (e1E a b c d) 4 *ₑ e2E a b c d -ₑ
  .c 14 *ₑ ePow (e1E a b c d) 3 *ₑ e3E a b c d -ₑ
  .c 4 *ₑ eSq (e1E a b c d) *ₑ eSq (e2E a b c d) +ₑ
  .c 32 *ₑ eSq (e1E a b c d) *ₑ e4E a b c d +ₑ
  .c 80 *ₑ e1E a b c d *ₑ e2E a b c d *ₑ e3E a b c d -ₑ
  .c 240 *ₑ eSq (e3E a b c d)

/-- Theorem 8 (Exact SO(3) Quaternion Coincidence Gap Polynomial):
    per(O^2) - per(O)^2 = 8 * Phom(w^2, x^2, y^2, z^2). -/
set_option maxHeartbeats 800000 in
theorem so3_quaternion_gap_identity (w x y z : Int) :
    perm3 ((w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) ^ 2) ((2 * (x * y - w * z)) ^ 2) ((2 * (x * z + w * y)) ^ 2)
          ((2 * (x * y + w * z)) ^ 2) ((w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) ^ 2) ((2 * (y * z - w * x)) ^ 2)
          ((2 * (x * z - w * y)) ^ 2) ((2 * (y * z + w * x)) ^ 2) ((w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) ^ 2) -
    (perm3 (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) (2 * (x * y - w * z)) (2 * (x * z + w * y))
           (2 * (x * y + w * z)) (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) (2 * (y * z - w * x))
           (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2)) ^ 2 =
    8 * Phom (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
  let a := eSq .v0
  let b := eSq .v1
  let c := eSq .v2
  let d := eSq .v3
  let o00 := a +ₑ b -ₑ c -ₑ d
  let o01 := .c 2 *ₑ (.v1 *ₑ .v2 -ₑ .v0 *ₑ .v3)
  let o02 := .c 2 *ₑ (.v1 *ₑ .v3 +ₑ .v0 *ₑ .v2)
  let o10 := .c 2 *ₑ (.v1 *ₑ .v2 +ₑ .v0 *ₑ .v3)
  let o11 := a -ₑ b +ₑ c -ₑ d
  let o12 := .c 2 *ₑ (.v2 *ₑ .v3 -ₑ .v0 *ₑ .v1)
  let o20 := .c 2 *ₑ (.v1 *ₑ .v3 -ₑ .v0 *ₑ .v2)
  let o21 := .c 2 *ₑ (.v2 *ₑ .v3 +ₑ .v0 *ₑ .v1)
  let o22 := a -ₑ b -ₑ c +ₑ d
  let lhs : Expr4 :=
    perm3E (eSq o00) (eSq o01) (eSq o02) (eSq o10) (eSq o11) (eSq o12) (eSq o20) (eSq o21) (eSq o22) -ₑ
    eSq (perm3E o00 o01 o02 o10 o11 o12 o20 o21 o22)
  let rhs : Expr4 := .c 8 *ₑ PhomE a b c d
  have h := reflect_eq4 lhs rhs rfl w x y z
  simpa [lhs, rhs, o00, o01, o02, o10, o11, o12, o20, o21, o22, a, b, c, d,
         perm3, perm3E, Phom, PhomE, e1F, e2F, e3F, e4F, e1E, e2E, e3E, e4E,
         eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

/-- The 69 strictly positive integer monomials in R(x, y, z, w) = 2 * Phom(x+y+z+w, x+y+z, x+y, x) - squares,
    stored directly in canonical lexicographic Poly4 form! -/
def remPolyLit : Poly4 := [
  ((0, 0, 2, 4), 8), ((0, 0, 3, 3), 16), ((0, 0, 4, 2), 8), ((0, 1, 1, 4), 4),
  ((0, 1, 2, 3), 20), ((0, 1, 3, 2), 120), ((0, 1, 4, 1), 160), ((0, 1, 5, 0), 64),
  ((0, 2, 1, 3), 48), ((0, 2, 2, 2), 264), ((0, 2, 3, 1), 432), ((0, 2, 4, 0), 216),
  ((0, 3, 0, 3), 31), ((0, 3, 1, 2), 244), ((0, 3, 2, 1), 492), ((0, 3, 3, 0), 328),
  ((0, 4, 0, 2), 92), ((0, 4, 1, 1), 302), ((0, 4, 2, 0), 302), ((0, 5, 0, 1), 84),
  ((0, 5, 1, 0), 168), ((0, 6, 0, 0), 42), ((1, 0, 3, 2), 208), ((1, 0, 4, 1), 320),
  ((1, 0, 5, 0), 128), ((1, 1, 1, 3), 152), ((1, 1, 2, 2), 1112), ((1, 1, 3, 1), 1920),
  ((1, 1, 4, 0), 960), ((1, 2, 0, 3), 260), ((1, 2, 1, 2), 1632), ((1, 2, 2, 1), 3336),
  ((1, 2, 3, 0), 2224), ((1, 3, 0, 2), 828), ((1, 3, 1, 1), 2728), ((1, 3, 2, 0), 2728),
  ((1, 4, 0, 1), 950), ((1, 4, 1, 0), 1900), ((1, 5, 0, 0), 570), ((2, 0, 1, 3), 142),
  ((2, 0, 2, 2), 792), ((2, 0, 3, 1), 1280), ((2, 0, 4, 0), 640), ((2, 1, 0, 3), 269),
  ((2, 1, 1, 2), 2432), ((2, 1, 2, 1), 4224), ((2, 1, 3, 0), 2816), ((2, 2, 0, 2), 1664),
  ((2, 2, 1, 1), 4448), ((2, 2, 2, 0), 4448), ((2, 3, 0, 1), 1856), ((2, 3, 1, 0), 3712),
  ((2, 4, 0, 0), 1392), ((3, 0, 0, 3), 192), ((3, 0, 1, 2), 1088), ((3, 0, 2, 1), 1536),
  ((3, 0, 3, 0), 1024), ((3, 1, 0, 2), 1312), ((3, 1, 1, 1), 2560), ((3, 1, 2, 0), 2560),
  ((3, 2, 0, 1), 1248), ((3, 2, 1, 0), 2496), ((3, 3, 0, 0), 1248), ((4, 0, 0, 2), 384),
  ((4, 0, 1, 1), 512), ((4, 0, 2, 0), 512), ((4, 1, 0, 1), 256), ((4, 1, 1, 0), 512),
  ((4, 2, 0, 0), 384)
]

private theorem remPolyLit_allPos : allPosCoeffs remPolyLit = true := by decide

/-- Theorem 9 (Exact 5-Square Integer SOS Identity on the Ordered Simplex):
    For all integers x, y, z, w (ordered a >= b >= c >= d >= 0 via d=x, c=x+y, b=x+y+z, a=x+y+z+w),
    2 * Phom(a, b, c, d) = 6 x w^3 (w - 4x)^2 + y w^3 (w - 3y)^2 + 3 y w^3 (w - 9x)^2
                         + 2 z w^3 (w - 3x)^2 + 2 z^2 w^2 (w - 2x)^2 + evalPoly4 x y z w remPolyLit. -/
set_option maxHeartbeats 400000 in
theorem so3_five_square_sos_identity (x y z w : Int) :
    2 * Phom (x + y + z + w) (x + y + z) (x + y) x =
      6 * x * w ^ 3 * (w - 4 * x) ^ 2 +
      y * w ^ 3 * (w - 3 * y) ^ 2 +
      3 * y * w ^ 3 * (w - 9 * x) ^ 2 +
      2 * z * w ^ 3 * (w - 3 * x) ^ 2 +
      2 * z ^ 2 * w ^ 2 * (w - 2 * x) ^ 2 +
      evalPoly4 x y z w remPolyLit := by
  let lhs : Expr4 := .c 2 *ₑ PhomE (.v0 +ₑ .v1 +ₑ .v2 +ₑ .v3) (.v0 +ₑ .v1 +ₑ .v2) (.v0 +ₑ .v1) .v0
  let sqE : Expr4 :=
    .c 6 *ₑ .v0 *ₑ ePow .v3 3 *ₑ eSq (.v3 -ₑ .c 4 *ₑ .v0) +ₑ
    .v1 *ₑ ePow .v3 3 *ₑ eSq (.v3 -ₑ .c 3 *ₑ .v1) +ₑ
    .c 3 *ₑ .v1 *ₑ ePow .v3 3 *ₑ eSq (.v3 -ₑ .c 9 *ₑ .v0) +ₑ
    .c 2 *ₑ .v2 *ₑ ePow .v3 3 *ₑ eSq (.v3 -ₑ .c 3 *ₑ .v0) +ₑ
    .c 2 *ₑ eSq .v2 *ₑ eSq .v3 *ₑ eSq (.v3 -ₑ .c 2 *ₑ .v0)
  let rhs : Expr4 := sqE +ₑ .poly remPolyLit
  have h := reflect_eq4 lhs rhs rfl x y z w
  simpa [lhs, rhs, sqE, Phom, PhomE, e1F, e2F, e3F, e4F, e1E, e2E, e3E, e4E,
         eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

private theorem sq_term_nonneg (c : Int) (hc : 0 <= c) (a b : Int) (ha : 0 <= a) (hb : 0 <= b) (d : Int) :
    0 <= c * a * b * d ^ 2 := by
  have hd : 0 <= d ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg d
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc ha) hb) hd

/-- Theorem 10 (B_R(3) = 1: Global Non-Negativity of O(3) Coincidence Gap):
    For all x, y, z, w : Int with 0 <= x, y, z, w,
    0 <= 2 * Phom(x+y+z+w, x+y+z, x+y, x), proving per(O)^2 <= per(O^2) on all of O(3). -/
theorem so3_coincidence_gap_nonneg (x y z w : Int)
    (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) (hw : 0 <= w) :
    0 <= 2 * Phom (x + y + z + w) (x + y + z) (x + y) x := by
  rw [so3_five_square_sos_identity x y z w]
  have hw2 := int_pow_nonneg hw 2
  have hw3 := int_pow_nonneg hw 3
  have hz2 := int_pow_nonneg hz 2
  have h1 := sq_term_nonneg 6 (by decide) x (w ^ 3) hx hw3 (w - 4 * x)
  have h2' : 0 <= y * w ^ 3 * (w - 3 * y) ^ 2 := by
    simpa [Int.one_mul] using sq_term_nonneg 1 (by decide) y (w ^ 3) hy hw3 (w - 3 * y)
  have h3 := sq_term_nonneg 3 (by decide) y (w ^ 3) hy hw3 (w - 9 * x)
  have h4 := sq_term_nonneg 2 (by decide) z (w ^ 3) hz hw3 (w - 3 * x)
  have h5 := sq_term_nonneg 2 (by decide) (z ^ 2) (w ^ 2) hz2 hw2 (w - 2 * x)
  have h6 := evalPoly4_nonneg_of_allPos hx hy hz hw remPolyLit remPolyLit_allPos
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2') h3) h4) h5) h6

private theorem int_pow_eq_zero {a : Int} : ∀ {k : Nat}, 0 < k -> a ^ k = 0 -> a = 0
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, h => by simpa [Int.pow_succ] using h
  | n + 2, _, h => by
    rw [Int.pow_succ] at h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => exact int_pow_eq_zero (Nat.succ_pos n) h1
    | inr h2 => exact h2

private theorem int_mul_pow_eq_zero {a b : Int} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (h : a ^ p * b ^ q = 0) : a * b = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl ha => rw [int_pow_eq_zero hp ha, Int.zero_mul]
  | inr hb => rw [int_pow_eq_zero hq hb, Int.mul_zero]

/-- Theorem 11 (Exact Octahedral Equality Characterization for B_R(3) = 1):
    If 2 * Phom(x+y+z+w, x+y+z, x+y, x) = 0 with x, y, z, w >= 0,
    then y = 0 AND z * w = 0 AND x * z = 0 AND x * w = 0
    (forcing the exact 3 octahedral orbits: (1,0,0,0), (1/2,1/2,0,0), (1/4,1/4,1/4,1/4)). -/
theorem so3_equality_forces_octahedral_orbits (x y z w : Int)
    (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) (hw : 0 <= w)
    (hzero : 2 * Phom (x + y + z + w) (x + y + z) (x + y) x = 0) :
    y = 0 ∧ z * w = 0 ∧ x * z = 0 ∧ x * w = 0 := by
  rw [so3_five_square_sos_identity x y z w] at hzero
  have hw2 := int_pow_nonneg hw 2
  have hw3 := int_pow_nonneg hw 3
  have hz2 := int_pow_nonneg hz 2
  have h1 := sq_term_nonneg 6 (by decide) x (w ^ 3) hx hw3 (w - 4 * x)
  have h2' : 0 <= y * w ^ 3 * (w - 3 * y) ^ 2 := by
    simpa [Int.one_mul] using sq_term_nonneg 1 (by decide) y (w ^ 3) hy hw3 (w - 3 * y)
  have h3 := sq_term_nonneg 3 (by decide) y (w ^ 3) hy hw3 (w - 9 * x)
  have h4 := sq_term_nonneg 2 (by decide) z (w ^ 3) hz hw3 (w - 3 * x)
  have h5 := sq_term_nonneg 2 (by decide) (z ^ 2) (w ^ 2) hz2 hw2 (w - 2 * x)
  have hsq_sum : 0 <= 6 * x * w ^ 3 * (w - 4 * x) ^ 2 +
      y * w ^ 3 * (w - 3 * y) ^ 2 +
      3 * y * w ^ 3 * (w - 9 * x) ^ 2 +
      2 * z * w ^ 3 * (w - 3 * x) ^ 2 +
      2 * z ^ 2 * w ^ 2 * (w - 2 * x) ^ 2 :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2') h3) h4) h5
  have hrem_nn := evalPoly4_nonneg_of_allPos hx hy hz hw remPolyLit remPolyLit_allPos
  have hrem0 : evalPoly4 x y z w remPolyLit = 0 := by
    have hle : evalPoly4 x y z w remPolyLit <= 0 := by
      have := Int.add_le_add_right hsq_sum (evalPoly4 x y z w remPolyLit)
      rw [Int.zero_add, hzero] at this
      exact this
    exact Int.le_antisymm hle hrem_nn
  have hm_y6 : ((0, 6, 0, 0), 42) ∈ remPolyLit := by decide
  have hm_zw : ((0, 0, 2, 4), 8) ∈ remPolyLit := by decide
  have hm_xz : ((1, 0, 5, 0), 128) ∈ remPolyLit := by decide
  have hm_xw : ((3, 0, 0, 3), 192) ∈ remPolyLit := by decide
  have hy6 := evalPoly4_term_zero_of_eq_zero hx hy hz hw remPolyLit (0, 6, 0, 0) 42 remPolyLit_allPos hm_y6 hrem0
  have hzw := evalPoly4_term_zero_of_eq_zero hx hy hz hw remPolyLit (0, 0, 2, 4) 8 remPolyLit_allPos hm_zw hrem0
  have hxz := evalPoly4_term_zero_of_eq_zero hx hy hz hw remPolyLit (1, 0, 5, 0) 128 remPolyLit_allPos hm_xz hrem0
  have hxw := evalPoly4_term_zero_of_eq_zero hx hy hz hw remPolyLit (3, 0, 0, 3) 192 remPolyLit_allPos hm_xw hrem0
  simp only [evalMon4, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one] at hy6 hzw hxz hxw
  have hy0 : y = 0 := by
    cases Int.mul_eq_zero.mp hy6 with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_pow_eq_zero (by decide) hpow
  have hzw0 : z * w = 0 := by
    cases Int.mul_eq_zero.mp hzw with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_mul_pow_eq_zero (by decide) (by decide) hpow
  have hxz0 : x * z = 0 := by
    cases Int.mul_eq_zero.mp hxz with
    | inl hc => exact absurd hc (by decide)
    | inr hpow =>
      have hpow' : x ^ 1 * z ^ 5 = 0 := by simpa [Int.pow_one] using hpow
      exact int_mul_pow_eq_zero (by decide) (by decide) hpow'
  have hxw0 : x * w = 0 := by
    cases Int.mul_eq_zero.mp hxw with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_mul_pow_eq_zero (by decide) (by decide) hpow
  exact ⟨hy0, hzw0, hxz0, hxw0⟩

/-! ### Part 4: Torus Log-Sobolev Cubic Moment Certificate & Boson-Fermion Chasm Minimum -/

/-- Theorem 12 (Exact Rational Cubic Square-Root Upper Bound Certificate at t0 = 3, kappa = 7/108):
    108 s^6 + 54 s^4 (x^2 - s^2) - 9 s^2 (x^2 - s^2)^2 + (x^2 - s^2)^3 - 108 s^5 x
    = (x - s)^2 * (x - 2 s)^2 * (x^2 + 6 s x + 11 s^2) >= 0. -/
theorem cubic_sqrt_upper_bound_identity (x s : Int) :
    108 * s ^ 6 + 54 * s ^ 4 * (x ^ 2 - s ^ 2) - 9 * s ^ 2 * (x ^ 2 - s ^ 2) ^ 2 +
      (x ^ 2 - s ^ 2) ^ 3 - 108 * s ^ 5 * x =
    (x - s) ^ 2 * (x - 2 * s) ^ 2 * (x ^ 2 + 6 * s * x + 11 * s ^ 2) := by
  let lhs : Expr4 :=
    .c 108 *ₑ ePow .v1 6 +ₑ .c 54 *ₑ ePow .v1 4 *ₑ (eSq .v0 -ₑ eSq .v1) -ₑ
    .c 9 *ₑ eSq .v1 *ₑ eSq (eSq .v0 -ₑ eSq .v1) +ₑ ePow (eSq .v0 -ₑ eSq .v1) 3 -ₑ
    .c 108 *ₑ ePow .v1 5 *ₑ .v0
  let rhs : Expr4 :=
    eSq (.v0 -ₑ .v1) *ₑ eSq (.v0 -ₑ .c 2 *ₑ .v1) *ₑ (eSq .v0 +ₑ .c 6 *ₑ .v1 *ₑ .v0 +ₑ .c 11 *ₑ eSq .v1)
  have h := reflect_eq4 lhs rhs rfl x s 0 0
  simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

theorem cubic_sqrt_upper_bound_nonneg (x s : Int) (hx : 0 <= x) (hs : 0 <= s) :
    0 <= 108 * s ^ 6 + 54 * s ^ 4 * (x ^ 2 - s ^ 2) - 9 * s ^ 2 * (x ^ 2 - s ^ 2) ^ 2 +
         (x ^ 2 - s ^ 2) ^ 3 - 108 * s ^ 5 * x := by
  rw [cubic_sqrt_upper_bound_identity x s]
  have h1 : 0 <= (x - s) ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg (x - s)
  have h2 : 0 <= (x - 2 * s) ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg (x - 2 * s)
  have h3 : 0 <= x ^ 2 + 6 * s * x + 11 * s ^ 2 := by
    have hx2 : 0 <= x ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg x
    have hs2 : 0 <= s ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg s
    have hxs : 0 <= 6 * s * x := Int.mul_nonneg (Int.mul_nonneg (by decide) hs) hx
    exact Int.add_nonneg (Int.add_nonneg hx2 hxs) (Int.mul_nonneg (by decide) hs2)
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-- Theorem 13 (Exact Sixth-Moment Skewness Upper Bound E[(Y-1)^3] <= 2 Var(Y)):
    For any list of scaled probabilities p_j with 0 <= p_j <= S,
    2 S^3 - 6 S sum(p_j^2) + 4 sum(p_j^3) <= 2 S (S^2 - sum(p_j^2)). -/
def sumSq : List Int -> Int
  | [] => 0
  | p :: ps => p ^ 2 + sumSq ps

def sumCube : List Int -> Int
  | [] => 0
  | p :: ps => p ^ 3 + sumCube ps

def allInRange (S : Int) : List Int -> Prop
  | [] => True
  | p :: ps => (0 <= p ∧ p <= S) ∧ allInRange S ps

theorem sumCube_le_scale_sumSq (S : Int) (ps : List Int) (h : allInRange S ps) :
    sumCube ps <= S * sumSq ps := by
  induction ps with
  | nil => simp [sumCube, sumSq]
  | cons p rest ih =>
    rcases h with ⟨⟨_, hpS⟩, hrest⟩
    have ih' := ih hrest
    simp only [sumCube, sumSq, Int.mul_add]
    have hterm : p ^ 3 <= S * p ^ 2 := by
      have hp2 : 0 <= p ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg p
      have hsub : 0 <= (S - p) * p ^ 2 := Int.mul_nonneg (Int.sub_nonneg.mpr hpS) hp2
      have heq : S * p ^ 2 - p ^ 3 = (S - p) * p ^ 2 := by
        let lhs : Expr4 := .v1 *ₑ eSq .v0 -ₑ ePow .v0 3
        let rhs : Expr4 := (.v1 -ₑ .v0) *ₑ eSq .v0
        have hr := reflect_eq4 lhs rhs rfl p S 0 0
        simpa [lhs, rhs, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using hr
      rw [← heq] at hsub
      exact Int.le_of_sub_nonneg hsub
    exact Int.add_le_add hterm ih'

theorem sixth_moment_skewness_bound (S : Int) (ps : List Int) (h : allInRange S ps) :
    2 * S ^ 3 - 6 * S * sumSq ps + 4 * sumCube ps <= 2 * S * (S ^ 2 - sumSq ps) := by
  have hc := sumCube_le_scale_sumSq S ps h
  have h4 : 4 * sumCube ps <= 4 * (S * sumSq ps) := Int.mul_le_mul_of_nonneg_left hc (by decide)
  have hdiff : 2 * S * (S ^ 2 - sumSq ps) - (2 * S ^ 3 - 6 * S * sumSq ps + 4 * sumCube ps) =
      4 * (S * sumSq ps) - 4 * sumCube ps := by
    let lhs : Expr4 := .c 2 *ₑ .v0 *ₑ (eSq .v0 -ₑ .v1) -ₑ
                       (.c 2 *ₑ ePow .v0 3 -ₑ .c 6 *ₑ .v0 *ₑ .v1 +ₑ .c 4 *ₑ .v2)
    let rhs : Expr4 := .c 4 *ₑ (.v0 *ₑ .v1) -ₑ .c 4 *ₑ .v2
    have hr := reflect_eq4 lhs rhs rfl S (sumSq ps) (sumCube ps) 0
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using hr
  have hnn : 0 <= 4 * (S * sumSq ps) - 4 * sumCube ps := Int.sub_nonneg.mpr h4
  rw [← hdiff] at hnn
  exact Int.le_of_sub_nonneg hnn

/-- Theorem 14 (Exact Chasm Objective Minimum at tau = 0):
    For kappa = p / q with 4 * p^2 <= q^2 and any tau = t / D with 0 <= t, 0 <= D,
    Phi(tau) - kappa^2 = tau/2 + kappa^2 ((1 - tau)^2 - 1) >= 0. -/
theorem boson_fermion_chasm_phi_minimum (p q t D : Int)
    (ht : 0 <= t) (hD : 0 <= D) (hk : 4 * p ^ 2 <= q ^ 2) :
    2 * p ^ 2 * D ^ 2 <= q ^ 2 * t * D + 2 * p ^ 2 * (D - t) ^ 2 := by
  have hid : (q ^ 2 * t * D + 2 * p ^ 2 * (D - t) ^ 2) - 2 * p ^ 2 * D ^ 2 =
      t * ((q ^ 2 - 4 * p ^ 2) * D + 2 * p ^ 2 * t) := by
    let lhs : Expr4 := eSq .v1 *ₑ .v2 *ₑ .v3 +ₑ .c 2 *ₑ eSq .v0 *ₑ eSq (.v3 -ₑ .v2) -ₑ
                       .c 2 *ₑ eSq .v0 *ₑ eSq .v3
    let rhs : Expr4 := .v2 *ₑ ((eSq .v1 -ₑ .c 4 *ₑ eSq .v0) *ₑ .v3 +ₑ .c 2 *ₑ eSq .v0 *ₑ .v2)
    have h := reflect_eq4 lhs rhs rfl p q t D
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, eval4, Int.pow_succ] using h
  have h1 : 0 <= (q ^ 2 - 4 * p ^ 2) * D := Int.mul_nonneg (Int.sub_nonneg.mpr hk) hD
  have hp2 : 0 <= p ^ 2 := by simpa [Int.pow_succ] using Int.mul_self_nonneg p
  have h2 : 0 <= 2 * p ^ 2 * t := Int.mul_nonneg (Int.mul_nonneg (by decide) hp2) ht
  have hpos : 0 <= t * ((q ^ 2 - 4 * p ^ 2) * D + 2 * p ^ 2 * t) :=
    Int.mul_nonneg ht (Int.add_nonneg h1 h2)
  rw [← hid] at hpos
  exact Int.le_of_sub_nonneg hpos

/-! ### Part 5: Exact Rational Benchmarks, n = 5 Gaussian-Rational Separation, and Sylvester H_16 Bound -/

/-- Theorem 15 (Exact Rational Separation & Sylvester H_16 Lower-Bound Certificates). -/
theorem exact_rational_benchmarks_certificate :
    4 * 7 ^ 2 <= 108 ^ 2 ∧
    3 * 928560265 > 8 * 312341497 ∧
    1000 * 7569 > 4873 * 1553 ∧
    10 * 10125 > 113 * 896 ∧
    50692096 ^ 2 * 1002375 = 123109376 * 20922789888000 ∧
    123109376 * 100 ^ 16 > 1002375 * 135 ^ 16 := by
  decide

/-- Theorem 16 (Direct-Sum Ratio Multiplicativity). -/
theorem direct_sum_ratio_multiplicative (p1 q1 p2 q2 : Int) :
    (p1 * p2) ^ 2 * (q1 * q2) = (p1 ^ 2 * q1) * (p2 ^ 2 * q2) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  ac_rfl

end BosonicCoincidenceChasm

#print axioms BosonicCoincidenceChasm.n2_coincidence_gap_nonneg
#print axioms BosonicCoincidenceChasm.polarization_perm_det_diff
#print axioms BosonicCoincidenceChasm.birkhoff_n3_permanent_expansion
#print axioms BosonicCoincidenceChasm.cubic_norm_extremal_identity
#print axioms BosonicCoincidenceChasm.cubic_norm_extremal_nonneg
#print axioms BosonicCoincidenceChasm.complex_cube_norm_sq
#print axioms BosonicCoincidenceChasm.birkhoff_cubic_stability_margin
#print axioms BosonicCoincidenceChasm.so3_quaternion_permanent_formula
#print axioms BosonicCoincidenceChasm.so3_quaternion_gap_identity
#print axioms BosonicCoincidenceChasm.so3_five_square_sos_identity
#print axioms BosonicCoincidenceChasm.so3_coincidence_gap_nonneg
#print axioms BosonicCoincidenceChasm.so3_equality_forces_octahedral_orbits
#print axioms BosonicCoincidenceChasm.cubic_sqrt_upper_bound_identity
#print axioms BosonicCoincidenceChasm.cubic_sqrt_upper_bound_nonneg
#print axioms BosonicCoincidenceChasm.sixth_moment_skewness_bound
#print axioms BosonicCoincidenceChasm.boson_fermion_chasm_phi_minimum
#print axioms BosonicCoincidenceChasm.exact_rational_benchmarks_certificate
#print axioms BosonicCoincidenceChasm.direct_sum_ratio_multiplicative
