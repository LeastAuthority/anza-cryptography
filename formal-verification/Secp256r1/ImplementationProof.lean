import Secp256r1.AddSubNegSpec
import Secp256r1.MulSpec
import Secp256r1.InvertSpec
import Secp256r1.InvertMontgomeryBoundary
import Secp256r1.BinaryGcdLoopBoundary
import Secp256r1.BinaryGcdProof
import Secp256r1.RustRefinesField

/-!
# Refinement of the translated Rust field operations

This file assembles the unconditional proofs that every translated public
field operation implements the corresponding Mathlib operation.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.ImplementationProof

open FieldQuotient CanonicalField

noncomputable section

/-- The translated zero, one, addition, subtraction, multiplication, and
negation entry points are literally the transported Mathlib operations on
canonical representatives. -/
structure RustRefinesRingOperations : Prop where
  zero : field.verification_zero = ok ((0 : Rep).1)
  one : field.verification_one = ok ((1 : Rep).1)
  add : ∀ x y : Rep,
    field.verification_add x.1 y.1 = ok ((x + y).1)
  sub : ∀ x y : Rep,
    field.verification_sub x.1 y.1 = ok ((x - y).1)
  mul : ∀ x y : Rep,
    field.verification_mul x.1 y.1 = ok ((x * y).1)
  neg : ∀ x : Rep,
    field.verification_neg x.1 = ok ((-x).1)

/-- No arithmetic assumption is needed for the ring-operation refinement. -/
theorem rustRefinesRingOperations : RustRefinesRingOperations where
  zero := RustRefinesFieldTarget.verification_zero_exact
  one := RustRefinesFieldTarget.verification_one_exact
  add := UnrolledOpsProof.verification_add_eq_rep
  sub := UnrolledOpsProof.verification_sub_eq_rep
  mul := MulRefinement.verification_mul_eq_rep
  neg := UnrolledOpsProof.verification_neg_eq_rep

/-- The generated structural zero test is false on every nonzero canonical
representative. -/
theorem is_zero_false (x : Rep) (hx : x ≠ 0) :
    field.FieldElement.is_zero x.1 = ok false := by
  have hraw : rawNat x.1 ≠ 0 := by
    intro hzero
    apply hx
    apply decodeRep_injective
    rw [decodeRep_zero]
    unfold decodeRep decodeRaw
    rw [hzero, Nat.cast_zero, zero_mul]
  obtain ⟨b, hrun, hb⟩ :=
    WP.spec_imp_exists (UnrolledOpsProof.is_zero_spec x.1)
  have hbFalse : b = false :=
    Bool.eq_false_of_not_eq_true (fun htrue => hraw (hb.mp htrue))
  simpa [hbFalse] using hrun

/-- Exact nonzero inversion is enough to assemble the complete operational
refinement record. -/
theorem rustRefinesField_of_invert
    (hinvert : ∀ x : Rep, x ≠ 0 →
      field.verification_invert x.1 = ok (some ((x⁻¹).1))) :
    RustRefinesFieldTarget.RustRefinesField where
  zero := RustRefinesFieldTarget.verification_zero_exact
  one := RustRefinesFieldTarget.verification_one_exact
  add := UnrolledOpsProof.verification_add_eq_rep
  sub := UnrolledOpsProof.verification_sub_eq_rep
  mul := MulRefinement.verification_mul_eq_rep
  neg := UnrolledOpsProof.verification_neg_eq_rep
  invert_zero := RustRefinesFieldTarget.verification_invert_zero_exact
  invert_nonzero := hinvert

/-- The exact generated binary-GCD contract plus the Montgomery boundary
contracts imply that every translated operation implements its Mathlib field
operation. This theorem has hypotheses, not axiom declarations. -/
theorem rustRefinesField_of_binary_gcd_and_boundary
    (hgcd : InvertRepObligation.BinaryGcdObligation)
    (hboundary : InvertRepObligation.MontgomeryBoundarySpecs) :
    RustRefinesFieldTarget.RustRefinesField := by
  apply rustRefinesField_of_invert
  intro x hx
  have hrefinement : InvertRepObligation.NonzeroInvertRefinement :=
    InvertRepObligation.binary_gcd_and_boundary_imply_refinement hgcd hboundary
  obtain ⟨y, hrun, hy⟩ :=
    InvertRepObligation.nonzero_invert_is_mathlib_inv hrefinement x hx
  simpa [hy] using hrun

/-- The exact contract of the three generated binary-GCD loops is sufficient
for full Rust/Mathlib field refinement. -/
theorem rustRefinesField_of_binary_gcd
    (hgcd : InvertRepObligation.BinaryGcdObligation) :
    RustRefinesFieldTarget.RustRefinesField :=
  rustRefinesField_of_binary_gcd_and_boundary hgcd
    InvertMontgomeryBoundary.montgomery_boundary_specs

/-- A contract for the generated outer loop is enough; the remaining
non-loop tail has already been proved in BinaryGcdLoopBoundary. -/
theorem rustRefinesField_of_outer_loop
    (hloop : BinaryGcdLoopBoundary.OuterLoopObligation) :
    RustRefinesFieldTarget.RustRefinesField :=
  rustRefinesField_of_binary_gcd
    (BinaryGcdLoopBoundary.outer_loop_implies_binary_gcd hloop)

/-- Every translated public field operation, including nonzero inversion,
implements its Mathlib field operation on canonical representatives. -/
theorem rustRefinesField :
    RustRefinesFieldTarget.RustRefinesField :=
  rustRefinesField_of_binary_gcd BinaryGcdProof.binary_gcd_obligation

#print axioms rustRefinesRingOperations
#print axioms is_zero_false
#print axioms rustRefinesField_of_binary_gcd
#print axioms rustRefinesField_of_outer_loop
#print axioms rustRefinesField

end
end Secp256r1.ImplementationProof
