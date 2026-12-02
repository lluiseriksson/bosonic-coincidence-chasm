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

/-! ### Part 0: Pure Constructive O(M)-Merge 4-Variable Polynomial Reflection (Zero Extra Axioms) -/

abbrev Mon4 := Nat × Nat × Nat × Nat
abbrev Poly4 := List (Mon4 × Int)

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
  | poly : Poly4 -> Expr4
  deriving Repr

/-- Pure constructive Nat comparison (zero Ord / zero Classical.choice). -/
def natCmp : Nat -> Nat -> Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | m + 1, n + 1 => natCmp m n

private theorem natCmp_eq_iff : ∀ (a b : Nat), natCmp a b = .eq -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => congrArg Nat.succ (natCmp_eq_iff m n h)

def monCmp (a b : Mon4) : Ordering :=
  match natCmp a.1 b.1 with
  | .eq =>
    match natCmp a.2.1 b.2.1 with
    | .eq =>
      match natCmp a.2.2.1 b.2.2.1 with
      | .eq => natCmp a.2.2.2 b.2.2.2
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

/-- Pure constructor-match zero test on Int (zero BEq, zero Decidable, zero Classical.choice). -/
def polyCons (m : Mon4) (k : Int) (rest : Poly4) : Poly4 :=
  match k with
  | Int.ofNat 0 => rest
  | _ => (m, k) :: rest

private theorem evalPoly4_polyCons (x0 x1 x2 x3 : Int) (m : Mon4) (k : Int) (rest : Poly4) :
    evalPoly4 x0 x1 x2 x3 (polyCons m k rest) =
      k * evalMon4 x0 x1 x2 x3 m + evalPoly4 x0 x1 x2 x3 rest := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change evalPoly4 x0 x1 x2 x3 rest = 0 * evalMon4 x0 x1 x2 x3 m + evalPoly4 x0 x1 x2 x3 rest
      rw [Int.zero_mul, Int.zero_add]
    | succ k' => rfl
  | negSucc n => rfl

def polyMergeStep (m1 : Mon4) (k1 : Int) (r1 : Poly4) (mergeR1 : Poly4 -> Poly4) : Poly4 -> Poly4
  | [] => (m1, k1) :: r1
  | (m2, k2) :: r2 =>
    match monCmp m1 m2 with
    | .lt => (m1, k1) :: mergeR1 ((m2, k2) :: r2)
    | .gt => (m2, k2) :: polyMergeStep m1 k1 r1 mergeR1 r2
    | .eq => polyCons m1 (k1 + k2) (mergeR1 r2)

def polyMerge : Poly4 -> Poly4 -> Poly4
  | [], q => q
  | (m1, k1) :: r1, q => polyMergeStep m1 k1 r1 (polyMerge r1) q

def polyNeg : Poly4 -> Poly4
  | [] => []
  | (m, k) :: rest => (m, -k) :: polyNeg rest

def polyMulTerm (m : Mon4) (k : Int) : Poly4 -> Poly4
  | [] => []
  | (m', k') :: rest => polyCons (monMul m m') (k * k') (polyMulTerm m k rest)

def polyMul : Poly4 -> Poly4 -> Poly4
  | [], _ => []
  | (m, k) :: rest, q => polyMerge (polyMulTerm m k q) (polyMul rest q)

def norm4 : Expr4 -> Poly4
  | .c k => polyCons (0, 0, 0, 0) k []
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
  cases h1 : natCmp a1 b1 <;> rw [h1] at h
  · contradiction
  · have e1 : a1 = b1 := natCmp_eq_iff a1 b1 h1
    cases h2 : natCmp a2 b2 <;> rw [h2] at h
    · contradiction
    · have e2 : a2 = b2 := natCmp_eq_iff a2 b2 h2
      cases h3 : natCmp a3 b3 <;> rw [h3] at h
      · contradiction
      · have e3 : a3 = b3 := natCmp_eq_iff a3 b3 h3
        have e4 : a4 = b4 := natCmp_eq_iff a4 b4 h
        subst e1; subst e2; subst e3; subst e4; rfl
      · contradiction
    · contradiction
  · contradiction

private theorem evalPoly4_polyMergeStep (x0 x1 x2 x3 : Int) (m1 : Mon4) (k1 : Int) (r1 : Poly4)
    (mergeR1 : Poly4 -> Poly4)
    (hR1 : ∀ q, evalPoly4 x0 x1 x2 x3 (mergeR1 q) = evalPoly4 x0 x1 x2 x3 r1 + evalPoly4 x0 x1 x2 x3 q) :
    ∀ q, evalPoly4 x0 x1 x2 x3 (polyMergeStep m1 k1 r1 mergeR1 q) =
      (k1 * evalMon4 x0 x1 x2 x3 m1 + evalPoly4 x0 x1 x2 x3 r1) + evalPoly4 x0 x1 x2 x3 q
  | [] => by simp [polyMergeStep, evalPoly4]
  | (m2, k2) :: r2 => by
    unfold polyMergeStep
    cases hcmp : monCmp m1 m2
    · simp only [evalPoly4, hR1]
      ac_rfl
    · have hm : m1 = m2 := monCmp_eq_iff m1 m2 hcmp
      subst hm
      rw [evalPoly4_polyCons, hR1, Int.add_mul]
      simp only [evalPoly4]
      ac_rfl
    · simp only [evalPoly4]
      rw [evalPoly4_polyMergeStep x0 x1 x2 x3 m1 k1 r1 mergeR1 hR1 r2]
      ac_rfl

private theorem evalPoly4_polyMerge (x0 x1 x2 x3 : Int) :
    ∀ p q, evalPoly4 x0 x1 x2 x3 (polyMerge p q) =
      evalPoly4 x0 x1 x2 x3 p + evalPoly4 x0 x1 x2 x3 q
  | [], q => by simp [polyMerge, evalPoly4]
  | (m1, k1) :: r1, q => by
    simp only [polyMerge, evalPoly4]
    exact evalPoly4_polyMergeStep x0 x1 x2 x3 m1 k1 r1 (polyMerge r1) (evalPoly4_polyMerge x0 x1 x2 x3 r1) q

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
    simp only [polyMulTerm, evalPoly4_polyCons, ih, evalPoly4, evalMon4_mul, Int.mul_add]
    have hterm : (k * k') * (evalMon4 x0 x1 x2 x3 m * evalMon4 x0 x1 x2 x3 m') =
        (k * evalMon4 x0 x1 x2 x3 m) * (k' * evalMon4 x0 x1 x2 x3 m') := by ac_rfl
    rw [hterm]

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
  | c k => simp [norm4, eval4, evalPoly4_polyCons, evalPoly4, evalMon4]
  | v0 => simp [norm4, eval4, evalPoly4, evalMon4, Int.pow_one]
  | v1 => simp [norm4, eval4, evalPoly4, evalMon4, Int.pow_one]
  | v2 => simp [norm4, eval4, evalPoly4, evalMon4, Int.pow_one]
  | v3 => simp [norm4, eval4, evalPoly4, evalMon4, Int.pow_one]
  | add a b iha ihb => simp [norm4, eval4, evalPoly4_polyMerge, iha, ihb]
  | sub a b iha ihb =>
    simp [norm4, eval4, evalPoly4_polyMerge, evalPoly4_polyNeg, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha => simp [norm4, eval4, evalPoly4_polyNeg, iha]
  | mul a b iha ihb => simp [norm4, eval4, evalPoly4_polyMul, iha, ihb]
  | poly p => rfl

theorem reflect_eq4 (e1 e2 : Expr4) (h : norm4 e1 = norm4 e2) (x0 x1 x2 x3 : Int) :
    eval4 x0 x1 x2 x3 e1 = eval4 x0 x1 x2 x3 e2 := by
  rw [← evalPoly4_norm4, ← evalPoly4_norm4, h]

/-! ### Helper Expr4 constructors & Constructive Zero-Axiom Positivity Engine -/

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

private theorem int_sq_nonneg (a : Int) : 0 <= a * a := by
  cases a with
  | ofNat n =>
    have h : Int.ofNat n * Int.ofNat n = Int.ofNat (n * n) := rfl
    rw [h]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_pow2_nonneg (a : Int) : 0 <= a ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  exact int_sq_nonneg a

private theorem int_pow_nonneg {a : Int} (ha : 0 <= a) (k : Nat) : 0 <= a ^ k := by
  induction k with
  | zero =>
    rw [Int.pow_zero]
    exact Int.natCast_nonneg 1
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha

private theorem evalMon4_nonneg {x0 x1 x2 x3 : Int}
    (h0 : 0 <= x0) (h1 : 0 <= x1) (h2 : 0 <= x2) (h3 : 0 <= x3) (m : Mon4) :
    0 <= evalMon4 x0 x1 x2 x3 m := by
  unfold evalMon4
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg h0 m.1) (int_pow_nonneg h1 m.2.1))
    (int_pow_nonneg h2 m.2.2.1)) (int_pow_nonneg h3 m.2.2.2)

def intIsPos : Int -> Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false

private theorem int_nonneg_of_isPos {k : Int} (h : intIsPos k = true) : 0 <= k := by
  cases k with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc _ => cases h

private theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem my_int_le_refl (a : Int) : a <= a := by
  have h : a - a = 0 := Int.sub_self a
  exact Int.le_of_sub_nonneg (by rw [h]; exact Int.natCast_nonneg 0)

private theorem my_int_eq_zero_of_nonneg_le_zero {a : Int} (h0 : 0 <= a) (h1 : a <= 0) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have h1' : Int.NonNeg (Int.negSucc m) := h1
      cases h1'
  | negSucc m =>
    have h0' : Int.NonNeg (Int.negSucc m) := h0
    cases h0'

private theorem my_int_add_le_add {a b c d : Int} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := by
  have hsub : 0 <= (b - a) + (d - c) := Int.add_nonneg (Int.sub_nonneg.mpr h1) (Int.sub_nonneg.mpr h2)
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    have hr := reflect_eq4 ((.v1 +ₑ .v3) -ₑ (.v0 +ₑ .v2)) ((.v1 -ₑ .v0) +ₑ (.v3 -ₑ .v2)) rfl a b c d
    simpa [eAdd, eSub, eval4] using hr
  rw [← heq] at hsub
  exact Int.le_of_sub_nonneg hsub

private theorem my_int_mul_le_mul_left {a b c : Int} (hc : 0 <= c) (hab : a <= b) : c * a <= c * b := by
  have hsub : 0 <= c * (b - a) := Int.mul_nonneg hc (Int.sub_nonneg.mpr hab)
  have heq : c * b - c * a = c * (b - a) := by
    have hr := reflect_eq4 (.v2 *ₑ .v1 -ₑ .v2 *ₑ .v0) (.v2 *ₑ (.v1 -ₑ .v0)) rfl a b c 0
    simpa [eSub, eMul, eval4] using hr
  rw [← heq] at hsub
  exact Int.le_of_sub_nonneg hsub

def allPosCoeffs : Poly4 -> Bool
  | [] => true
  | (_, k) :: rest => intIsPos k && allPosCoeffs rest

private theorem evalPoly4_nonneg_of_allPos {x0 x1 x2 x3 : Int}
    (h0 : 0 <= x0) (h1 : 0 <= x1) (h2 : 0 <= x2) (h3 : 0 <= x3) :
    ∀ (p : Poly4), allPosCoeffs p = true -> 0 <= evalPoly4 x0 x1 x2 x3 p
  | [], _ => Int.natCast_nonneg 0
  | (m, k) :: rest, hp => by
    unfold allPosCoeffs at hp
    have hsplit := bool_and_split hp
    have hk : 0 <= k := int_nonneg_of_isPos hsplit.1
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
    have hsplit := bool_and_split hp
    have hk' : 0 <= k' := int_nonneg_of_isPos hsplit.1
    have hhd : 0 <= k' * evalMon4 x0 x1 x2 x3 m' := Int.mul_nonneg hk' (evalMon4_nonneg h0 h1 h2 h3 m')
    have htl : 0 <= evalPoly4 x0 x1 x2 x3 rest := evalPoly4_nonneg_of_allPos h0 h1 h2 h3 rest hsplit.2
    simp only [evalPoly4] at hzero
    have hhd0 : k' * evalMon4 x0 x1 x2 x3 m' = 0 := by
      have hle : k' * evalMon4 x0 x1 x2 x3 m' <= 0 := by
        have := my_int_add_le_add (my_int_le_refl (k' * evalMon4 x0 x1 x2 x3 m')) htl
        rw [Int.add_zero, hzero] at this
        exact this
      exact my_int_eq_zero_of_nonneg_le_zero hhd hle
    have htl0 : evalPoly4 x0 x1 x2 x3 rest = 0 := by
      rw [hhd0, Int.zero_add] at hzero
      exact hzero
    cases hmem with
    | head => exact hhd0
    | tail _ hmem' => exact evalPoly4_term_zero_of_eq_zero h0 h1 h2 h3 rest m k hsplit.2 hmem' htl0

/-! ### Part 1: Exact n = 2 Orthogonal / Unitary Coincidence Bound -/

/-- Theorem 1 (n = 2): per(O^2) - per(O)^2 = (c^4 + s^4) - (c^2 - s^2)^2 = 2 c^2 s^2 >= 0. -/
theorem n2_coincidence_gap_nonneg (c s : Int) :
    0 <= (c ^ 4 + s ^ 4) - (c ^ 2 - s ^ 2) ^ 2 := by
  have hid : (c ^ 4 + s ^ 4) - (c ^ 2 - s ^ 2) ^ 2 = 2 * ((c * s) * (c * s)) := by
    let lhs : Expr4 := (ePow .v0 4 +ₑ ePow .v1 4) -ₑ eSq (eSq .v0 -ₑ eSq .v1)
    let rhs : Expr4 := .c 2 *ₑ ((.v0 *ₑ .v1) *ₑ (.v0 *ₑ .v1))
    have h := reflect_eq4 lhs rhs rfl c s 0 0
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h
  rw [hid]
  exact Int.mul_nonneg (by decide) (int_sq_nonneg (c * s))

/-! ### Part 2: Exact n = 3 Complex Unitary Permanent Identity & Birkhoff Cubic Bound -/

/-- Theorem 2 (Exact 3x3 Polarization Identity). -/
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

def b_d02P : Poly4 := [((0, 1, 0, 0), -1), ((1, 0, 0, 0), -1)]
def b_d12P : Poly4 := [((0, 0, 0, 1), -1), ((0, 0, 1, 0), -1)]
def b_d20P : Poly4 := [((0, 0, 1, 0), -1), ((1, 0, 0, 0), -1)]
def b_d21P : Poly4 := [((0, 0, 0, 1), -1), ((0, 1, 0, 0), -1)]
def b_d22P : Poly4 := [((0, 0, 0, 1), 1), ((0, 0, 1, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1)]

set_option maxHeartbeats 800000 in
/-- Theorem 3 (Exact 3x3 Birkhoff Permanent Expansion):
    For 3 B = J_3 + D (D zero row/column sums): 2 per(J_3 + D) = 12 + ||D||_F^2 + 2 per(D). -/
theorem birkhoff_n3_permanent_expansion (a b c d : Int) :
    2 * perm3 (1 + a) (1 + b) (1 - a - b)
              (1 + c) (1 + d) (1 - c - d)
              (1 - a - c) (1 - b - d) (1 + a + b + c + d) =
    12 + (a ^ 2 + b ^ 2 + (-a - b) ^ 2 +
          c ^ 2 + d ^ 2 + (-c - d) ^ 2 +
          (-a - c) ^ 2 + (-b - d) ^ 2 + (a + b + c + d) ^ 2) +
    2 * perm3 a b (-a - b) c d (-c - d) (-a - c) (-b - d) (a + b + c + d) := by
  have hd02 : evalPoly4 a b c d b_d02P = -a - b := by
    have h := reflect_eq4 (.poly b_d02P) (.c 0 -ₑ .v0 -ₑ .v1) rfl a b c d
    simpa [eSub, eval4] using h
  have hd12 : evalPoly4 a b c d b_d12P = -c - d := by
    have h := reflect_eq4 (.poly b_d12P) (.c 0 -ₑ .v2 -ₑ .v3) rfl a b c d
    simpa [eSub, eval4] using h
  have hd20 : evalPoly4 a b c d b_d20P = -a - c := by
    have h := reflect_eq4 (.poly b_d20P) (.c 0 -ₑ .v0 -ₑ .v2) rfl a b c d
    simpa [eSub, eval4] using h
  have hd21 : evalPoly4 a b c d b_d21P = -b - d := by
    have h := reflect_eq4 (.poly b_d21P) (.c 0 -ₑ .v1 -ₑ .v3) rfl a b c d
    simpa [eSub, eval4] using h
  have hd22 : evalPoly4 a b c d b_d22P = a + b + c + d := by
    have h := reflect_eq4 (.poly b_d22P) (.v0 +ₑ .v1 +ₑ .v2 +ₑ .v3) rfl a b c d
    simpa [eAdd, eval4] using h
  let lhs : Expr4 := .c 2 *ₑ perm3E (.c 1 +ₑ .v0) (.c 1 +ₑ .v1) (.c 1 +ₑ .poly b_d02P)
                                    (.c 1 +ₑ .v2) (.c 1 +ₑ .v3) (.c 1 +ₑ .poly b_d12P)
                                    (.c 1 +ₑ .poly b_d20P) (.c 1 +ₑ .poly b_d21P) (.c 1 +ₑ .poly b_d22P)
  let frob : Expr4 := eSq .v0 +ₑ eSq .v1 +ₑ eSq (.poly b_d02P) +ₑ eSq .v2 +ₑ eSq .v3 +ₑ eSq (.poly b_d12P) +ₑ
                      eSq (.poly b_d20P) +ₑ eSq (.poly b_d21P) +ₑ eSq (.poly b_d22P)
  let rhs : Expr4 := .c 12 +ₑ frob +ₑ
                     .c 2 *ₑ perm3E .v0 .v1 (.poly b_d02P) .v2 .v3 (.poly b_d12P) (.poly b_d20P) (.poly b_d21P) (.poly b_d22P)
  have h := reflect_eq4 lhs rhs rfl a b c d
  have h1 : 1 + (-a - b) = 1 - a - b := by
    have hr := reflect_eq4 (.c 1 +ₑ (.c 0 -ₑ .v0 -ₑ .v1)) (.c 1 -ₑ .v0 -ₑ .v1) rfl a b 0 0
    simpa [eAdd, eSub, eval4] using hr
  have h2 : 1 + (-c - d) = 1 - c - d := by
    have hr := reflect_eq4 (.c 1 +ₑ (.c 0 -ₑ .v0 -ₑ .v1)) (.c 1 -ₑ .v0 -ₑ .v1) rfl c d 0 0
    simpa [eAdd, eSub, eval4] using hr
  have h3 : 1 + (-a - c) = 1 - a - c := by
    have hr := reflect_eq4 (.c 1 +ₑ (.c 0 -ₑ .v0 -ₑ .v1)) (.c 1 -ₑ .v0 -ₑ .v1) rfl a c 0 0
    simpa [eAdd, eSub, eval4] using hr
  have h4 : 1 + (-b - d) = 1 - b - d := by
    have hr := reflect_eq4 (.c 1 +ₑ (.c 0 -ₑ .v0 -ₑ .v1)) (.c 1 -ₑ .v0 -ₑ .v1) rfl b d 0 0
    simpa [eAdd, eSub, eval4] using hr
  have h5 : 1 + (a + b + c + d) = 1 + a + b + c + d := by
    have hr := reflect_eq4 (.c 1 +ₑ (.v0 +ₑ .v1 +ₑ .v2 +ₑ .v3)) (.c 1 +ₑ .v0 +ₑ .v1 +ₑ .v2 +ₑ .v3) rfl a b c d
    simpa [eAdd, eval4] using hr
  simpa [lhs, rhs, frob, hd02, hd12, hd20, hd21, hd22, h1, h2, h3, h4, h5,
         perm3, perm3E, eAdd, eSub, eMul, eSq, eval4, Int.pow_succ] using h

/-- Theorem 4 (Exact Zero-Sum Cubic Extremal Identity & Inequality). -/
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
  have h1 : 0 <= (b ^ 2 - a ^ 2) ^ 2 := int_pow2_nonneg (b ^ 2 - a ^ 2)
  have h2 : 0 <= 2 * b ^ 2 + a ^ 2 :=
    Int.add_nonneg (Int.mul_nonneg (by decide) (int_pow2_nonneg b)) (int_pow2_nonneg a)
  have hprod : 0 <= (b ^ 2 - a ^ 2) ^ 2 * (2 * b ^ 2 + a ^ 2) := Int.mul_nonneg h1 h2
  rw [← hid] at hprod
  exact Int.le_of_sub_nonneg hprod

/-- Theorem 5 (Complex Cube Norm-Squared Identity). -/
theorem complex_cube_norm_sq (s r : Int) :
    (s ^ 3 - 3 * r ^ 2 * s) ^ 2 + (3 * r * s ^ 2 - r ^ 3) ^ 2 = (s ^ 2 + r ^ 2) ^ 3 := by
  let lhs : Expr4 := eSq (ePow .v0 3 -ₑ .c 3 *ₑ eSq .v1 *ₑ .v0) +ₑ
                     eSq (.c 3 *ₑ .v1 *ₑ eSq .v0 -ₑ ePow .v1 3)
  let rhs : Expr4 := ePow (eSq .v0 +ₑ eSq .v1) 3
  have h := reflect_eq4 lhs rhs rfl s r 0 0
  simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h

/-- Theorem 6 (Exact Birkhoff Cubic Stability Margin). -/
theorem birkhoff_cubic_stability_margin (R2 S2 : Int) (hbd : R2 <= 2 * S2) :
    2 * R2 ^ 3 <= 4 * S2 * R2 ^ 2 := by
  have hdiff : 4 * S2 * R2 ^ 2 - 2 * R2 ^ 3 = 2 * R2 ^ 2 * (2 * S2 - R2) := by
    let lhs : Expr4 := .c 4 *ₑ .v1 *ₑ eSq .v0 -ₑ .c 2 *ₑ ePow .v0 3
    let rhs : Expr4 := .c 2 *ₑ eSq .v0 *ₑ (.c 2 *ₑ .v1 -ₑ .v0)
    have h := reflect_eq4 lhs rhs rfl R2 S2 0 0
    simpa [lhs, rhs, eAdd, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using h
  have hpos : 0 <= 2 * R2 ^ 2 * (2 * S2 - R2) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow2_nonneg R2)) (Int.sub_nonneg.mpr hbd)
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

def o00P : Poly4 := [((0, 0, 0, 2), -1), ((0, 0, 2, 0), -1), ((0, 2, 0, 0), 1), ((2, 0, 0, 0), 1)]
def o00SqP : Poly4 := [
  ((0, 0, 0, 4), 1), ((0, 0, 2, 2), 2), ((0, 0, 4, 0), 1), ((0, 2, 0, 2), -2),
  ((0, 2, 2, 0), -2), ((0, 4, 0, 0), 1), ((2, 0, 0, 2), -2), ((2, 0, 2, 0), -2),
  ((2, 2, 0, 0), 2), ((4, 0, 0, 0), 1)
]
def o01P : Poly4 := [((0, 1, 1, 0), 2), ((1, 0, 0, 1), -2)]
def o01SqP : Poly4 := [((0, 2, 2, 0), 4), ((1, 1, 1, 1), -8), ((2, 0, 0, 2), 4)]
def o02P : Poly4 := [((0, 1, 0, 1), 2), ((1, 0, 1, 0), 2)]
def o02SqP : Poly4 := [((0, 2, 0, 2), 4), ((1, 1, 1, 1), 8), ((2, 0, 2, 0), 4)]
def o10P : Poly4 := [((0, 1, 1, 0), 2), ((1, 0, 0, 1), 2)]
def o10SqP : Poly4 := [((0, 2, 2, 0), 4), ((1, 1, 1, 1), 8), ((2, 0, 0, 2), 4)]
def o11P : Poly4 := [((0, 0, 0, 2), -1), ((0, 0, 2, 0), 1), ((0, 2, 0, 0), -1), ((2, 0, 0, 0), 1)]
def o11SqP : Poly4 := [
  ((0, 0, 0, 4), 1), ((0, 0, 2, 2), -2), ((0, 0, 4, 0), 1), ((0, 2, 0, 2), 2),
  ((0, 2, 2, 0), -2), ((0, 4, 0, 0), 1), ((2, 0, 0, 2), -2), ((2, 0, 2, 0), 2),
  ((2, 2, 0, 0), -2), ((4, 0, 0, 0), 1)
]
def o12P : Poly4 := [((0, 0, 1, 1), 2), ((1, 1, 0, 0), -2)]
def o12SqP : Poly4 := [((0, 0, 2, 2), 4), ((1, 1, 1, 1), -8), ((2, 2, 0, 0), 4)]
def o20P : Poly4 := [((0, 1, 0, 1), 2), ((1, 0, 1, 0), -2)]
def o20SqP : Poly4 := [((0, 2, 0, 2), 4), ((1, 1, 1, 1), -8), ((2, 0, 2, 0), 4)]
def o21P : Poly4 := [((0, 0, 1, 1), 2), ((1, 1, 0, 0), 2)]
def o21SqP : Poly4 := [((0, 0, 2, 2), 4), ((1, 1, 1, 1), 8), ((2, 2, 0, 0), 4)]
def o22P : Poly4 := [((0, 0, 0, 2), 1), ((0, 0, 2, 0), -1), ((0, 2, 0, 0), -1), ((2, 0, 0, 0), 1)]
def o22SqP : Poly4 := [
  ((0, 0, 0, 4), 1), ((0, 0, 2, 2), -2), ((0, 0, 4, 0), 1), ((0, 2, 0, 2), -2),
  ((0, 2, 2, 0), 2), ((0, 4, 0, 0), 1), ((2, 0, 0, 2), 2), ((2, 0, 2, 0), -2),
  ((2, 2, 0, 0), -2), ((4, 0, 0, 0), 1)
]
def e1Q_P : Poly4 := [((0, 0, 0, 2), 1), ((0, 0, 2, 0), 1), ((0, 2, 0, 0), 1), ((2, 0, 0, 0), 1)]
def e2Q_P : Poly4 := [
  ((0, 0, 2, 2), 1), ((0, 2, 0, 2), 1), ((0, 2, 2, 0), 1), ((2, 0, 0, 2), 1),
  ((2, 0, 2, 0), 1), ((2, 2, 0, 0), 1)
]
def e3Q_P : Poly4 := [((0, 2, 2, 2), 1), ((2, 0, 2, 2), 1), ((2, 2, 0, 2), 1), ((2, 2, 2, 0), 1)]
def e4Q_P : Poly4 := [((2, 2, 2, 2), 1)]
def perOQ_P : Poly4 := [
  ((0, 0, 0, 6), 1), ((0, 0, 2, 4), -5), ((0, 0, 4, 2), -5), ((0, 0, 6, 0), 1),
  ((0, 2, 0, 4), -5), ((0, 2, 2, 2), 30), ((0, 2, 4, 0), -5), ((0, 4, 0, 2), -5),
  ((0, 4, 2, 0), -5), ((0, 6, 0, 0), 1), ((2, 0, 0, 4), -5), ((2, 0, 2, 2), 30),
  ((2, 0, 4, 0), -5), ((2, 2, 0, 2), 30), ((2, 2, 2, 0), 30), ((2, 4, 0, 0), -5),
  ((4, 0, 0, 2), -5), ((4, 0, 2, 0), -5), ((4, 2, 0, 0), -5), ((6, 0, 0, 0), 1)
]
def t0SqP : Poly4 := [
  ((0, 0, 0, 12), 1), ((0, 0, 2, 10), -2), ((0, 0, 4, 8), -1), ((0, 0, 6, 6), 4),
  ((0, 0, 8, 4), -1), ((0, 0, 10, 2), -2), ((0, 0, 12, 0), 1), ((0, 2, 0, 10), -2),
  ((0, 2, 2, 8), 6), ((0, 2, 4, 6), -4), ((0, 2, 6, 4), -4), ((0, 2, 8, 2), 6),
  ((0, 2, 10, 0), -2), ((0, 4, 0, 8), -1), ((0, 4, 2, 6), -4), ((0, 4, 4, 4), 10),
  ((0, 4, 6, 2), -4), ((0, 4, 8, 0), -1), ((0, 6, 0, 6), 4), ((0, 6, 2, 4), -4),
  ((0, 6, 4, 2), -4), ((0, 6, 6, 0), 4), ((0, 8, 0, 4), -1), ((0, 8, 2, 2), 6),
  ((0, 8, 4, 0), -1), ((0, 10, 0, 2), -2), ((0, 10, 2, 0), -2), ((0, 12, 0, 0), 1),
  ((2, 0, 0, 10), -2), ((2, 0, 2, 8), 6), ((2, 0, 4, 6), -4), ((2, 0, 6, 4), -4),
  ((2, 0, 8, 2), 6), ((2, 0, 10, 0), -2), ((2, 2, 0, 8), 6), ((2, 2, 2, 6), -8),
  ((2, 2, 4, 4), 4), ((2, 2, 6, 2), -8), ((2, 2, 8, 0), 6), ((2, 4, 0, 6), -4),
  ((2, 4, 2, 4), 4), ((2, 4, 4, 2), 4), ((2, 4, 6, 0), -4), ((2, 6, 0, 4), -4),
  ((2, 6, 2, 2), -8), ((2, 6, 4, 0), -4), ((2, 8, 0, 2), 6), ((2, 8, 2, 0), 6),
  ((2, 10, 0, 0), -2), ((4, 0, 0, 8), -1), ((4, 0, 2, 6), -4), ((4, 0, 4, 4), 10),
  ((4, 0, 6, 2), -4), ((4, 0, 8, 0), -1), ((4, 2, 0, 6), -4), ((4, 2, 2, 4), 4),
  ((4, 2, 4, 2), 4), ((4, 2, 6, 0), -4), ((4, 4, 0, 4), 10), ((4, 4, 2, 2), 4),
  ((4, 4, 4, 0), 10), ((4, 6, 0, 2), -4), ((4, 6, 2, 0), -4), ((4, 8, 0, 0), -1),
  ((6, 0, 0, 6), 4), ((6, 0, 2, 4), -4), ((6, 0, 4, 2), -4), ((6, 0, 6, 0), 4),
  ((6, 2, 0, 4), -4), ((6, 2, 2, 2), -8), ((6, 2, 4, 0), -4), ((6, 4, 0, 2), -4),
  ((6, 4, 2, 0), -4), ((6, 6, 0, 0), 4), ((8, 0, 0, 4), -1), ((8, 0, 2, 2), 6),
  ((8, 0, 4, 0), -1), ((8, 2, 0, 2), 6), ((8, 2, 2, 0), 6), ((8, 4, 0, 0), -1),
  ((10, 0, 0, 2), -2), ((10, 0, 2, 0), -2), ((10, 2, 0, 0), -2), ((12, 0, 0, 0), 1)
]
def t1SqP : Poly4 := [
  ((0, 4, 4, 4), 64), ((1, 3, 3, 5), -128), ((1, 3, 5, 3), -128), ((1, 5, 3, 3), -128),
  ((2, 2, 2, 6), 64), ((2, 2, 4, 4), 256), ((2, 2, 6, 2), 64), ((2, 4, 2, 4), 256),
  ((2, 4, 4, 2), 256), ((2, 6, 2, 2), 64), ((3, 1, 3, 5), -128), ((3, 1, 5, 3), -128),
  ((3, 3, 1, 5), -128), ((3, 3, 3, 3), -512), ((3, 3, 5, 1), -128), ((3, 5, 1, 3), -128),
  ((3, 5, 3, 1), -128), ((4, 0, 4, 4), 64), ((4, 2, 2, 4), 256), ((4, 2, 4, 2), 256),
  ((4, 4, 0, 4), 64), ((4, 4, 2, 2), 256), ((4, 4, 4, 0), 64), ((5, 1, 3, 3), -128),
  ((5, 3, 1, 3), -128), ((5, 3, 3, 1), -128), ((6, 2, 2, 2), 64)
]
def t2SqP : Poly4 := [
  ((0, 4, 4, 4), 64), ((1, 3, 3, 5), 128), ((1, 3, 5, 3), 128), ((1, 5, 3, 3), 128),
  ((2, 2, 2, 6), 64), ((2, 2, 4, 4), 256), ((2, 2, 6, 2), 64), ((2, 4, 2, 4), 256),
  ((2, 4, 4, 2), 256), ((2, 6, 2, 2), 64), ((3, 1, 3, 5), 128), ((3, 1, 5, 3), 128),
  ((3, 3, 1, 5), 128), ((3, 3, 3, 3), 512), ((3, 3, 5, 1), 128), ((3, 5, 1, 3), 128),
  ((3, 5, 3, 1), 128), ((4, 0, 4, 4), 64), ((4, 2, 2, 4), 256), ((4, 2, 4, 2), 256),
  ((4, 4, 0, 4), 64), ((4, 4, 2, 2), 256), ((4, 4, 4, 0), 64), ((5, 1, 3, 3), 128),
  ((5, 3, 1, 3), 128), ((5, 3, 3, 1), 128), ((6, 2, 2, 2), 64)
]
def t3SqP : Poly4 := [
  ((0, 0, 4, 8), 16), ((0, 0, 6, 6), 32), ((0, 0, 8, 4), 16), ((0, 2, 4, 6), -32),
  ((0, 2, 6, 4), -32), ((0, 4, 4, 4), 16), ((2, 0, 4, 6), -32), ((2, 0, 6, 4), -32),
  ((2, 2, 2, 6), -32), ((2, 2, 4, 4), -32), ((2, 2, 6, 2), -32), ((2, 4, 2, 4), 64),
  ((2, 4, 4, 2), 64), ((2, 6, 2, 2), -32), ((4, 0, 4, 4), 16), ((4, 2, 2, 4), 64),
  ((4, 2, 4, 2), 64), ((4, 4, 0, 4), 16), ((4, 4, 2, 2), -32), ((4, 4, 4, 0), 16),
  ((4, 6, 0, 2), -32), ((4, 6, 2, 0), -32), ((4, 8, 0, 0), 16), ((6, 2, 2, 2), -32),
  ((6, 4, 0, 2), -32), ((6, 4, 2, 0), -32), ((6, 6, 0, 0), 32), ((8, 4, 0, 0), 16)
]
def t4SqP : Poly4 := [
  ((0, 4, 4, 4), 16), ((0, 4, 6, 2), -32), ((0, 4, 8, 0), 16), ((0, 6, 4, 2), -32),
  ((0, 6, 6, 0), 32), ((0, 8, 4, 0), 16), ((2, 2, 2, 6), -32), ((2, 2, 4, 4), 64),
  ((2, 2, 6, 2), -32), ((2, 4, 2, 4), 64), ((2, 4, 4, 2), -32), ((2, 4, 6, 0), -32),
  ((2, 6, 2, 2), -32), ((2, 6, 4, 0), -32), ((4, 0, 0, 8), 16), ((4, 0, 2, 6), -32),
  ((4, 0, 4, 4), 16), ((4, 2, 0, 6), -32), ((4, 2, 2, 4), -32), ((4, 2, 4, 2), 64),
  ((4, 4, 0, 4), 16), ((4, 4, 2, 2), 64), ((4, 4, 4, 0), 16), ((6, 0, 0, 6), 32),
  ((6, 0, 2, 4), -32), ((6, 2, 0, 4), -32), ((6, 2, 2, 2), -32), ((8, 0, 0, 4), 16)
]
def t5SqP : Poly4 := [
  ((0, 4, 0, 8), 16), ((0, 4, 2, 6), -32), ((0, 4, 4, 4), 16), ((0, 6, 0, 6), 32),
  ((0, 6, 2, 4), -32), ((0, 8, 0, 4), 16), ((2, 2, 2, 6), -32), ((2, 2, 4, 4), 64),
  ((2, 2, 6, 2), -32), ((2, 4, 0, 6), -32), ((2, 4, 2, 4), -32), ((2, 4, 4, 2), 64),
  ((2, 6, 0, 4), -32), ((2, 6, 2, 2), -32), ((4, 0, 4, 4), 16), ((4, 0, 6, 2), -32),
  ((4, 0, 8, 0), 16), ((4, 2, 2, 4), 64), ((4, 2, 4, 2), -32), ((4, 2, 6, 0), -32),
  ((4, 4, 0, 4), 16), ((4, 4, 2, 2), 64), ((4, 4, 4, 0), 16), ((6, 0, 4, 2), -32),
  ((6, 0, 6, 0), 32), ((6, 2, 2, 2), -32), ((6, 2, 4, 0), -32), ((8, 0, 4, 0), 16)
]
def perOQ_SqP : Poly4 := [
  ((0, 0, 0, 12), 1), ((0, 0, 2, 10), -10), ((0, 0, 4, 8), 15), ((0, 0, 6, 6), 52),
  ((0, 0, 8, 4), 15), ((0, 0, 10, 2), -10), ((0, 0, 12, 0), 1), ((0, 2, 0, 10), -10),
  ((0, 2, 2, 8), 110), ((0, 2, 4, 6), -260), ((0, 2, 6, 4), -260), ((0, 2, 8, 2), 110),
  ((0, 2, 10, 0), -10), ((0, 4, 0, 8), 15), ((0, 4, 2, 6), -260), ((0, 4, 4, 4), 1050),
  ((0, 4, 6, 2), -260), ((0, 4, 8, 0), 15), ((0, 6, 0, 6), 52), ((0, 6, 2, 4), -260),
  ((0, 6, 4, 2), -260), ((0, 6, 6, 0), 52), ((0, 8, 0, 4), 15), ((0, 8, 2, 2), 110),
  ((0, 8, 4, 0), 15), ((0, 10, 0, 2), -10), ((0, 10, 2, 0), -10), ((0, 12, 0, 0), 1),
  ((2, 0, 0, 10), -10), ((2, 0, 2, 8), 110), ((2, 0, 4, 6), -260), ((2, 0, 6, 4), -260),
  ((2, 0, 8, 2), 110), ((2, 0, 10, 0), -10), ((2, 2, 0, 8), 110), ((2, 2, 2, 6), -840),
  ((2, 2, 4, 4), 1300), ((2, 2, 6, 2), -840), ((2, 2, 8, 0), 110), ((2, 4, 0, 6), -260),
  ((2, 4, 2, 4), 1300), ((2, 4, 4, 2), 1300), ((2, 4, 6, 0), -260), ((2, 6, 0, 4), -260),
  ((2, 6, 2, 2), -840), ((2, 6, 4, 0), -260), ((2, 8, 0, 2), 110), ((2, 8, 2, 0), 110),
  ((2, 10, 0, 0), -10), ((4, 0, 0, 8), 15), ((4, 0, 2, 6), -260), ((4, 0, 4, 4), 1050),
  ((4, 0, 6, 2), -260), ((4, 0, 8, 0), 15), ((4, 2, 0, 6), -260), ((4, 2, 2, 4), 1300),
  ((4, 2, 4, 2), 1300), ((4, 2, 6, 0), -260), ((4, 4, 0, 4), 1050), ((4, 4, 2, 2), 1300),
  ((4, 4, 4, 0), 1050), ((4, 6, 0, 2), -260), ((4, 6, 2, 0), -260), ((4, 8, 0, 0), 15),
  ((6, 0, 0, 6), 52), ((6, 0, 2, 4), -260), ((6, 0, 4, 2), -260), ((6, 0, 6, 0), 52),
  ((6, 2, 0, 4), -260), ((6, 2, 2, 2), -840), ((6, 2, 4, 0), -260), ((6, 4, 0, 2), -260),
  ((6, 4, 2, 0), -260), ((6, 6, 0, 0), 52), ((8, 0, 0, 4), 15), ((8, 0, 2, 2), 110),
  ((8, 0, 4, 0), 15), ((8, 2, 0, 2), 110), ((8, 2, 2, 0), 110), ((8, 4, 0, 0), 15),
  ((10, 0, 0, 2), -10), ((10, 0, 2, 0), -10), ((10, 2, 0, 0), -10), ((12, 0, 0, 0), 1)
]
def phomQ_P : Poly4 := [
  ((0, 0, 2, 10), 1), ((0, 0, 6, 6), -2), ((0, 0, 10, 2), 1), ((0, 2, 0, 10), 1),
  ((0, 2, 2, 8), -13), ((0, 2, 4, 6), 28), ((0, 2, 6, 4), 28), ((0, 2, 8, 2), -13),
  ((0, 2, 10, 0), 1), ((0, 4, 2, 6), 28), ((0, 4, 4, 4), -108), ((0, 4, 6, 2), 28),
  ((0, 6, 0, 6), -2), ((0, 6, 2, 4), 28), ((0, 6, 4, 2), 28), ((0, 6, 6, 0), -2),
  ((0, 8, 2, 2), -13), ((0, 10, 0, 2), 1), ((0, 10, 2, 0), 1), ((2, 0, 0, 10), 1),
  ((2, 0, 2, 8), -13), ((2, 0, 4, 6), 28), ((2, 0, 6, 4), 28), ((2, 0, 8, 2), -13),
  ((2, 0, 10, 0), 1), ((2, 2, 0, 8), -13), ((2, 2, 2, 6), 108), ((2, 2, 4, 4), -86),
  ((2, 2, 6, 2), 108), ((2, 2, 8, 0), -13), ((2, 4, 0, 6), 28), ((2, 4, 2, 4), -86),
  ((2, 4, 4, 2), -86), ((2, 4, 6, 0), 28), ((2, 6, 0, 4), 28), ((2, 6, 2, 2), 108),
  ((2, 6, 4, 0), 28), ((2, 8, 0, 2), -13), ((2, 8, 2, 0), -13), ((2, 10, 0, 0), 1),
  ((4, 0, 2, 6), 28), ((4, 0, 4, 4), -108), ((4, 0, 6, 2), 28), ((4, 2, 0, 6), 28),
  ((4, 2, 2, 4), -86), ((4, 2, 4, 2), -86), ((4, 2, 6, 0), 28), ((4, 4, 0, 4), -108),
  ((4, 4, 2, 2), -86), ((4, 4, 4, 0), -108), ((4, 6, 0, 2), 28), ((4, 6, 2, 0), 28),
  ((6, 0, 0, 6), -2), ((6, 0, 2, 4), 28), ((6, 0, 4, 2), 28), ((6, 0, 6, 0), -2),
  ((6, 2, 0, 4), 28), ((6, 2, 2, 2), 108), ((6, 2, 4, 0), 28), ((6, 4, 0, 2), 28),
  ((6, 4, 2, 0), 28), ((6, 6, 0, 0), -2), ((8, 0, 2, 2), -13), ((8, 2, 0, 2), -13),
  ((8, 2, 2, 0), -13), ((10, 0, 0, 2), 1), ((10, 0, 2, 0), 1), ((10, 2, 0, 0), 1)
]

set_option maxHeartbeats 800000 in
/-- Theorem 7 (Exact SO(3) Quaternion Permanent Identity):
    per(O(w, x, y, z)) = e1^3 - 8 e1 e2 + 48 e3 in (w^2, x^2, y^2, z^2). -/
theorem so3_quaternion_permanent_formula (w x y z : Int) :
    perm3 (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) (2 * (x * y - w * z)) (2 * (x * z + w * y))
          (2 * (x * y + w * z)) (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) (2 * (y * z - w * x))
          (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) =
    (e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2)) ^ 3 -
      8 * e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) * e2F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) +
      48 * e3F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
  have h00 : evalPoly4 w x y z o00P = w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 := by
    have h := reflect_eq4 (.poly o00P) (eSq .v0 +ₑ eSq .v1 -ₑ eSq .v2 -ₑ eSq .v3) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have h01 : evalPoly4 w x y z o01P = 2 * (x * y - w * z) := by
    have h := reflect_eq4 (.poly o01P) (.c 2 *ₑ (.v1 *ₑ .v2 -ₑ .v0 *ₑ .v3)) rfl w x y z
    simpa [eSub, eMul, eval4] using h
  have h02 : evalPoly4 w x y z o02P = 2 * (x * z + w * y) := by
    have h := reflect_eq4 (.poly o02P) (.c 2 *ₑ (.v1 *ₑ .v3 +ₑ .v0 *ₑ .v2)) rfl w x y z
    simpa [eAdd, eMul, eval4] using h
  have h10 : evalPoly4 w x y z o10P = 2 * (x * y + w * z) := by
    have h := reflect_eq4 (.poly o10P) (.c 2 *ₑ (.v1 *ₑ .v2 +ₑ .v0 *ₑ .v3)) rfl w x y z
    simpa [eAdd, eMul, eval4] using h
  have h11 : evalPoly4 w x y z o11P = w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2 := by
    have h := reflect_eq4 (.poly o11P) (eSq .v0 -ₑ eSq .v1 +ₑ eSq .v2 -ₑ eSq .v3) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have h12 : evalPoly4 w x y z o12P = 2 * (y * z - w * x) := by
    have h := reflect_eq4 (.poly o12P) (.c 2 *ₑ (.v2 *ₑ .v3 -ₑ .v0 *ₑ .v1)) rfl w x y z
    simpa [eSub, eMul, eval4] using h
  have h20 : evalPoly4 w x y z o20P = 2 * (x * z - w * y) := by
    have h := reflect_eq4 (.poly o20P) (.c 2 *ₑ (.v1 *ₑ .v3 -ₑ .v0 *ₑ .v2)) rfl w x y z
    simpa [eSub, eMul, eval4] using h
  have h21 : evalPoly4 w x y z o21P = 2 * (y * z + w * x) := by
    have h := reflect_eq4 (.poly o21P) (.c 2 *ₑ (.v2 *ₑ .v3 +ₑ .v0 *ₑ .v1)) rfl w x y z
    simpa [eAdd, eMul, eval4] using h
  have h22 : evalPoly4 w x y z o22P = w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 := by
    have h := reflect_eq4 (.poly o22P) (eSq .v0 -ₑ eSq .v1 -ₑ eSq .v2 +ₑ eSq .v3) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have he1 : evalPoly4 w x y z e1Q_P = e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e1Q_P) (e1E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e1F, e1E, eAdd, eSq, eval4, Int.pow_succ] using h
  have he2 : evalPoly4 w x y z e2Q_P = e2F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e2Q_P) (e2E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e2F, e2E, eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have he3 : evalPoly4 w x y z e3Q_P = e3F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e3Q_P) (e3E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e3F, e3E, eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have hL := reflect_eq4
    (perm3E (.poly o00P) (.poly o01P) (.poly o02P) (.poly o10P) (.poly o11P) (.poly o12P) (.poly o20P) (.poly o21P) (.poly o22P))
    (.poly perOQ_P) rfl w x y z
  have hR := reflect_eq4
    (ePow (.poly e1Q_P) 3 -ₑ .c 8 *ₑ .poly e1Q_P *ₑ .poly e2Q_P +ₑ .c 48 *ₑ .poly e3Q_P)
    (.poly perOQ_P) rfl w x y z
  have hcomb : eval4 w x y z (perm3E (.poly o00P) (.poly o01P) (.poly o02P) (.poly o10P) (.poly o11P) (.poly o12P) (.poly o20P) (.poly o21P) (.poly o22P)) =
               eval4 w x y z (ePow (.poly e1Q_P) 3 -ₑ .c 8 *ₑ .poly e1Q_P *ₑ .poly e2Q_P +ₑ .c 48 *ₑ .poly e3Q_P) :=
    hL.trans hR.symm
  simpa [h00, h01, h02, h10, h11, h12, h20, h21, h22, he1, he2, he3,
         perm3, perm3E, eAdd, eSub, eMul, ePow, eval4, Int.pow_succ] using hcomb

set_option maxHeartbeats 1200000 in
/-- Theorem 8 (Exact SO(3) Quaternion Coincidence Gap Polynomial):
    per(O^2) - per(O)^2 = 8 * Phom(w^2, x^2, y^2, z^2). -/
theorem so3_quaternion_gap_identity (w x y z : Int) :
    perm3 ((w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) ^ 2) ((2 * (x * y - w * z)) ^ 2) ((2 * (x * z + w * y)) ^ 2)
          ((2 * (x * y + w * z)) ^ 2) ((w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) ^ 2) ((2 * (y * z - w * x)) ^ 2)
          ((2 * (x * z - w * y)) ^ 2) ((2 * (y * z + w * x)) ^ 2) ((w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) ^ 2) -
    (perm3 (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) (2 * (x * y - w * z)) (2 * (x * z + w * y))
           (2 * (x * y + w * z)) (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) (2 * (y * z - w * x))
           (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2)) ^ 2 =
    8 * Phom (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
  rw [so3_quaternion_permanent_formula w x y z]
  have hs00 : evalPoly4 w x y z o00SqP = (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) ^ 2 := by
    have h := reflect_eq4 (.poly o00SqP) (eSq (eSq .v0 +ₑ eSq .v1 -ₑ eSq .v2 -ₑ eSq .v3)) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have hs01 : evalPoly4 w x y z o01SqP = (2 * (x * y - w * z)) ^ 2 := by
    have h := reflect_eq4 (.poly o01SqP) (eSq (.c 2 *ₑ (.v1 *ₑ .v2 -ₑ .v0 *ₑ .v3))) rfl w x y z
    simpa [eSub, eMul, eSq, eval4, Int.pow_succ] using h
  have hs02 : evalPoly4 w x y z o02SqP = (2 * (x * z + w * y)) ^ 2 := by
    have h := reflect_eq4 (.poly o02SqP) (eSq (.c 2 *ₑ (.v1 *ₑ .v3 +ₑ .v0 *ₑ .v2))) rfl w x y z
    simpa [eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have hs10 : evalPoly4 w x y z o10SqP = (2 * (x * y + w * z)) ^ 2 := by
    have h := reflect_eq4 (.poly o10SqP) (eSq (.c 2 *ₑ (.v1 *ₑ .v2 +ₑ .v0 *ₑ .v3))) rfl w x y z
    simpa [eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have hs11 : evalPoly4 w x y z o11SqP = (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) ^ 2 := by
    have h := reflect_eq4 (.poly o11SqP) (eSq (eSq .v0 -ₑ eSq .v1 +ₑ eSq .v2 -ₑ eSq .v3)) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have hs12 : evalPoly4 w x y z o12SqP = (2 * (y * z - w * x)) ^ 2 := by
    have h := reflect_eq4 (.poly o12SqP) (eSq (.c 2 *ₑ (.v2 *ₑ .v3 -ₑ .v0 *ₑ .v1))) rfl w x y z
    simpa [eSub, eMul, eSq, eval4, Int.pow_succ] using h
  have hs20 : evalPoly4 w x y z o20SqP = (2 * (x * z - w * y)) ^ 2 := by
    have h := reflect_eq4 (.poly o20SqP) (eSq (.c 2 *ₑ (.v1 *ₑ .v3 -ₑ .v0 *ₑ .v2))) rfl w x y z
    simpa [eSub, eMul, eSq, eval4, Int.pow_succ] using h
  have hs21 : evalPoly4 w x y z o21SqP = (2 * (y * z + w * x)) ^ 2 := by
    have h := reflect_eq4 (.poly o21SqP) (eSq (.c 2 *ₑ (.v2 *ₑ .v3 +ₑ .v0 *ₑ .v1))) rfl w x y z
    simpa [eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have hs22 : evalPoly4 w x y z o22SqP = (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) ^ 2 := by
    have h := reflect_eq4 (.poly o22SqP) (eSq (eSq .v0 -ₑ eSq .v1 -ₑ eSq .v2 +ₑ eSq .v3)) rfl w x y z
    simpa [eAdd, eSub, eSq, eval4, Int.pow_succ] using h
  have he1 : evalPoly4 w x y z e1Q_P = e1F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e1Q_P) (e1E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e1F, e1E, eAdd, eSq, eval4, Int.pow_succ] using h
  have he2 : evalPoly4 w x y z e2Q_P = e2F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e2Q_P) (e2E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e2F, e2E, eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have he3 : evalPoly4 w x y z e3Q_P = e3F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e3Q_P) (e3E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e3F, e3E, eAdd, eMul, eSq, eval4, Int.pow_succ] using h
  have he4 : evalPoly4 w x y z e4Q_P = e4F (w ^ 2) (x ^ 2) (y ^ 2) (z ^ 2) := by
    have h := reflect_eq4 (.poly e4Q_P) (e4E (eSq .v0) (eSq .v1) (eSq .v2) (eSq .v3)) rfl w x y z
    simpa [e4F, e4E, eMul, eSq, eval4, Int.pow_succ] using h
  have ht0 := reflect_eq4 (.poly o00SqP *ₑ .poly o11SqP *ₑ .poly o22SqP) (.poly t0SqP) rfl w x y z
  have ht1 := reflect_eq4 (.poly o01SqP *ₑ .poly o12SqP *ₑ .poly o20SqP) (.poly t1SqP) rfl w x y z
  have ht2 := reflect_eq4 (.poly o02SqP *ₑ .poly o10SqP *ₑ .poly o21SqP) (.poly t2SqP) rfl w x y z
  have ht3 := reflect_eq4 (.poly o00SqP *ₑ .poly o12SqP *ₑ .poly o21SqP) (.poly t3SqP) rfl w x y z
  have ht4 := reflect_eq4 (.poly o01SqP *ₑ .poly o10SqP *ₑ .poly o22SqP) (.poly t4SqP) rfl w x y z
  have ht5 := reflect_eq4 (.poly o02SqP *ₑ .poly o11SqP *ₑ .poly o20SqP) (.poly t5SqP) rfl w x y z
  have hperO := reflect_eq4 (ePow (.poly e1Q_P) 3 -ₑ .c 8 *ₑ .poly e1Q_P *ₑ .poly e2Q_P +ₑ .c 48 *ₑ .poly e3Q_P) (.poly perOQ_P) rfl w x y z
  have hperOSq := reflect_eq4 (eSq (.poly perOQ_P)) (.poly perOQ_SqP) rfl w x y z
  have hPhom := reflect_eq4
    (ePow (.poly e1Q_P) 4 *ₑ .poly e2Q_P -ₑ .c 14 *ₑ ePow (.poly e1Q_P) 3 *ₑ .poly e3Q_P -ₑ
     .c 4 *ₑ eSq (.poly e1Q_P) *ₑ eSq (.poly e2Q_P) +ₑ .c 32 *ₑ eSq (.poly e1Q_P) *ₑ .poly e4Q_P +ₑ
     .c 80 *ₑ .poly e1Q_P *ₑ .poly e2Q_P *ₑ .poly e3Q_P -ₑ .c 240 *ₑ eSq (.poly e3Q_P))
    (.poly phomQ_P) rfl w x y z
  have hFinal := reflect_eq4
    ((.poly t0SqP +ₑ .poly t1SqP +ₑ .poly t2SqP +ₑ .poly t3SqP +ₑ .poly t4SqP +ₑ .poly t5SqP) -ₑ .poly perOQ_SqP)
    (.c 8 *ₑ .poly phomQ_P) rfl w x y z
  simp only [perm3, Phom]
  rw [← hs00, ← hs01, ← hs02, ← hs10, ← hs11, ← hs12, ← hs20, ← hs21, ← hs22, ← he1, ← he2, ← he3, ← he4]
  simp only [eAdd, eSub, eMul, eSq, ePow, eval4, Int.one_mul] at ht0 ht1 ht2 ht3 ht4 ht5 hperO hperOSq hPhom hFinal
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [ht0, ht1, ht2, ht3, ht4, ht5, hperO, hperOSq, hPhom]
  exact hFinal

/-- The 69 strictly positive integer monomials in R(x, y, z, w) = 2 * Phom(x+y+z+w, x+y+z, x+y, x) - squares. -/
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

set_option maxHeartbeats 800000 in
/-- Theorem 9 (Exact 5-Square Integer SOS Identity on the Ordered Simplex). -/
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
    0 <= c * a * b * d ^ 2 :=
  Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc ha) hb) (int_pow2_nonneg d)

/-- Theorem 10 (B_R(3) = 1: Global Non-Negativity of O(3) Coincidence Gap). -/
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

private theorem my_int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => exact Or.inl rfl
    | succ m' =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ n' =>
          have h' : Int.ofNat ((m' + 1) * (n' + 1)) = Int.ofNat 0 := h
          injection h' with hnat
          exact absurd hnat (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')))
      | negSucc n' =>
        have h' : Int.negSucc ((m' + 1) * (n' + 1) - 1) = Int.ofNat 0 := by
          change Int.negOfNat ((m' + 1) * (n' + 1)) = Int.ofNat 0 at h
          have hpos : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
          cases hk : (m' + 1) * (n' + 1) with
          | zero => rw [hk] at hpos; cases hpos
          | succ k => rw [hk] at h; exact h
        cases h'
  | negSucc m' =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        change Int.negOfNat ((m' + 1) * (n' + 1)) = Int.ofNat 0 at h
        have hpos : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
        cases hk : (m' + 1) * (n' + 1) with
        | zero => rw [hk] at hpos; cases hpos
        | succ k => rw [hk] at h; cases h
    | negSucc n' =>
      have h' : Int.ofNat ((m' + 1) * (n' + 1)) = Int.ofNat 0 := h
      injection h' with hnat
      exact absurd hnat (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')))

private theorem int_pow_eq_zero {a : Int} : ∀ {k : Nat}, 0 < k -> a ^ k = 0 -> a = 0
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, h => by simpa [Int.pow_succ] using h
  | n + 2, _, h => by
    rw [Int.pow_succ] at h
    cases my_int_mul_eq_zero h with
    | inl h1 => exact int_pow_eq_zero (Nat.succ_pos n) h1
    | inr h2 => exact h2

private theorem int_mul_pow_eq_zero {a b : Int} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (h : a ^ p * b ^ q = 0) : a * b = 0 := by
  cases my_int_mul_eq_zero h with
  | inl ha => rw [int_pow_eq_zero hp ha, Int.zero_mul]
  | inr hb => rw [int_pow_eq_zero hq hb, Int.mul_zero]

/-- Theorem 11 (Exact Octahedral Equality Characterization for B_R(3) = 1). -/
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
      have := my_int_add_le_add hsq_sum (my_int_le_refl (evalPoly4 x y z w remPolyLit))
      rw [Int.zero_add, hzero] at this
      exact this
    exact my_int_eq_zero_of_nonneg_le_zero hrem_nn hle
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
    cases my_int_mul_eq_zero hy6 with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_pow_eq_zero (by decide) hpow
  have hzw0 : z * w = 0 := by
    cases my_int_mul_eq_zero hzw with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_mul_pow_eq_zero (by decide) (by decide) hpow
  have hxz0 : x * z = 0 := by
    cases my_int_mul_eq_zero hxz with
    | inl hc => exact absurd hc (by decide)
    | inr hpow =>
      have hpow' : x ^ 1 * z ^ 5 = 0 := by simpa [Int.pow_one] using hpow
      exact int_mul_pow_eq_zero (by decide) (by decide) hpow'
  have hxw0 : x * w = 0 := by
    cases my_int_mul_eq_zero hxw with
    | inl hc => exact absurd hc (by decide)
    | inr hpow => exact int_mul_pow_eq_zero (by decide) (by decide) hpow
  exact ⟨hy0, hzw0, hxz0, hxw0⟩

/-! ### Part 4: Torus Log-Sobolev Cubic Moment Certificate & Boson-Fermion Chasm Minimum -/

/-- Theorem 12 (Exact Rational Cubic Square-Root Upper Bound Certificate at t0 = 3, kappa = 7/108). -/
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
  have h1 : 0 <= (x - s) ^ 2 := int_pow2_nonneg (x - s)
  have h2 : 0 <= (x - 2 * s) ^ 2 := int_pow2_nonneg (x - 2 * s)
  have h3 : 0 <= x ^ 2 + 6 * s * x + 11 * s ^ 2 := by
    have hxs : 0 <= 6 * s * x := Int.mul_nonneg (Int.mul_nonneg (by decide) hs) hx
    exact Int.add_nonneg (Int.add_nonneg (int_pow2_nonneg x) hxs) (Int.mul_nonneg (by decide) (int_pow2_nonneg s))
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-- Theorem 13 (Exact Sixth-Moment Skewness Upper Bound E[(Y-1)^3] <= 2 Var(Y)). -/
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
  | nil =>
    change 0 <= S * 0
    rw [Int.mul_zero]
    exact Int.natCast_nonneg 0
  | cons p rest ih =>
    rcases h with ⟨⟨_, hpS⟩, hrest⟩
    have ih' := ih hrest
    simp only [sumCube, sumSq, Int.mul_add]
    have hterm : p ^ 3 <= S * p ^ 2 := by
      have hsub : 0 <= (S - p) * p ^ 2 := Int.mul_nonneg (Int.sub_nonneg.mpr hpS) (int_pow2_nonneg p)
      have heq : S * p ^ 2 - p ^ 3 = (S - p) * p ^ 2 := by
        let lhs : Expr4 := .v1 *ₑ eSq .v0 -ₑ ePow .v0 3
        let rhs : Expr4 := (.v1 -ₑ .v0) *ₑ eSq .v0
        have hr := reflect_eq4 lhs rhs rfl p S 0 0
        simpa [lhs, rhs, eSub, eMul, eSq, ePow, eval4, Int.pow_succ] using hr
      rw [← heq] at hsub
      exact Int.le_of_sub_nonneg hsub
    exact my_int_add_le_add hterm ih'

theorem sixth_moment_skewness_bound (S : Int) (ps : List Int) (h : allInRange S ps) :
    2 * S ^ 3 - 6 * S * sumSq ps + 4 * sumCube ps <= 2 * S * (S ^ 2 - sumSq ps) := by
  have hc := sumCube_le_scale_sumSq S ps h
  have h4 : 4 * sumCube ps <= 4 * (S * sumSq ps) := my_int_mul_le_mul_left (Int.natCast_nonneg 4) hc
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

/-- Theorem 14 (Exact Chasm Objective Minimum at tau = 0). -/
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
  have h2 : 0 <= 2 * p ^ 2 * t := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow2_nonneg p)) ht
  have hpos : 0 <= t * ((q ^ 2 - 4 * p ^ 2) * D + 2 * p ^ 2 * t) :=
    Int.mul_nonneg ht (Int.add_nonneg h1 h2)
  rw [← hid] at hpos
  exact Int.le_of_sub_nonneg hpos

/-! ### Part 5: Exact Rational Benchmarks & Direct-Sum Multiplicativity -/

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
