import Secp256r1.CanonicalField

/-!
# Mathematical square-root exponent for P-256

The Rust compressed-point parser computes `x ^ ((p + 1) / 4)` and then checks
the candidate by squaring it.  Since the P-256 prime is `3 mod 4`, this file
isolates the algebraic completeness fact needed later: if `x` is already a
square, the candidate passes that check.  The evaluator proof for Rust's
byte/bit exponentiation loop is deliberately kept separate.
-/

namespace Secp256r1.FieldSqrtMath

open FieldQuotient

/-- The exponent encoded by Rust's `P_PLUS_ONE_DIV_4` byte array. -/
abbrev SqrtExponent : Nat := (P + 1) / 4

theorem four_mul_sqrtExponent : 4 * SqrtExponent = P + 1 := by
  norm_num [SqrtExponent, P]

/-- Raising a square to `(p + 1) / 4` produces a value whose square is the
original square.  This form includes zero and therefore needs no side
condition. -/
theorem sqrtExponent_candidate_square (y : F) :
    (((y ^ 2) ^ SqrtExponent) ^ 2) = y ^ 2 := by
  calc
    ((y ^ 2) ^ SqrtExponent) ^ 2 = y ^ (2 * SqrtExponent * 2) := by
      rw [pow_mul, pow_mul]
    _ = y ^ (P + 1) := by
      congr 1
    _ = y ^ P * y := by rw [pow_succ]
    _ = y ^ 2 := by rw [ZMod.pow_card]; ring

/-- Equivalent formulation for an arbitrary known square. -/
theorem sqrtExponent_candidate_square_of_eq_square (x y : F)
    (hxy : x = y ^ 2) :
    (x ^ SqrtExponent) ^ 2 = x := by
  subst x
  exact sqrtExponent_candidate_square y

/-- The candidate for a known square is one of its two square roots. -/
theorem sqrtExponent_candidate_eq_or_eq_neg (y : F) :
    (y ^ 2) ^ SqrtExponent = y ∨
      (y ^ 2) ^ SqrtExponent = -y := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  exact sqrtExponent_candidate_square y

/-- Negation flips the least-significant bit of every nonzero canonical
P-256 field value because the modulus is odd. -/
theorem neg_val_mod_two_ne (y : F) (hy : y ≠ 0) :
    (-y).val % 2 ≠ y.val % 2 := by
  rw [ZMod.neg_val, if_neg hy]
  have hylt := y.val_lt
  change (P - y.val) % 2 ≠ y.val % 2
  norm_num [P] at hylt ⊢
  omega

/-- Of the two square roots, the canonical-value parity bit selects exactly
one (with the zero root handled automatically). -/
theorem eq_of_sq_eq_sq_of_val_mod_two_eq (candidate y : F)
    (hsq : candidate ^ 2 = y ^ 2)
    (hparity : candidate.val % 2 = y.val % 2) :
    candidate = y := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · by_cases hy : y = 0
    · simpa [hy] using h
    · exfalso
      apply neg_val_mod_two_ne y hy
      rw [← h]
      exact hparity

#print axioms sqrtExponent_candidate_square
#print axioms sqrtExponent_candidate_square_of_eq_square
#print axioms sqrtExponent_candidate_eq_or_eq_neg
#print axioms neg_val_mod_two_ne
#print axioms eq_of_sq_eq_sq_of_val_mod_two_eq

end Secp256r1.FieldSqrtMath
