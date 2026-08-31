import Secp256r1.CurveRepresentations
import Secp256r1.CurveFieldPrimitiveSpec
import Secp256r1.SquareSpec

/-!
# Exact generated projective-to-affine conversion

This closes the evaluator boundary needed by projective serialization.  The
result is the unique canonical Rust affine encoding of the Mathlib point
represented by a well-formed Rust projective input.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveToAffineSpec

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open CanonicalField CurveRepresentations P256Curve
open CurveRepresentations.ProjectiveRep

noncomputable section

local instance : DecidableEq Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep

/-- The actual generated Rust evaluator returns the canonical affine encoding
of the projective input's semantic Mathlib point. -/
theorem projective_to_affine_exact (p : RPoint) :
    group.ProjectivePoint.to_affine p.1 =
      ok (AffineRep.ofMathlib p.toAffine).1 := by
  unfold group.ProjectivePoint.to_affine
  by_cases hzraw : p.1.z = zeroRaw
  · have hpzero : p.toAffine = 0 := p.toAffine_of_z_eq_zeroRaw hzraw
    have hzeroRaw : (0 : Rep).1 = zeroRaw := by
      rw [← RustRefinesFieldTarget.zeroRep_eq_zero]
      exact generated_zero
    have hinvert : field.FieldElement.invert p.1.z = ok none := by
      rw [hzraw, ← hzeroRaw]
      simpa only [field.verification_invert] using
        ImplementationProof.rustRefinesField.invert_zero
    simp only [hinvert, bind_tc_ok]
    rw [hpzero, AffineRep.ofMathlib_zero]
    change ok group.AffinePoint.IDENTITY = ok rustAffineIdentity
    congr 1
    unfold group.AffinePoint.IDENTITY rustAffineIdentity
    rw [generated_zero]
  · have hz : p.z ≠ 0 := p.z_ne_zero_of_ne_zeroRaw hzraw
    have hinvert :
        field.FieldElement.invert p.1.z = ok (some ((p.z⁻¹).1)) := by
      simpa only [field.verification_invert] using
        ImplementationProof.rustRefinesField.invert_nonzero p.z hz
    simp only [hinvert, bind_tc_ok]
    simp only [SquareRefinement.field_square_eq_rep, bind_tc_ok]
    change
      (do
        let fe ←
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.x.1 (p.z⁻¹ * p.z⁻¹).1
        let fe1 ←
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.y.1 (p.z⁻¹ * p.z⁻¹).1
        let fe2 ←
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            fe1 (p.z⁻¹).1
        ok ({ x := fe, y := fe2, infinity := false } : group.AffinePoint)) =
      ok (AffineRep.ofMathlib p.toAffine).1
    have hmulX := CurveFieldPrimitiveSpec.mul_exact
      p.x (p.z⁻¹ * p.z⁻¹)
    have hmulY := CurveFieldPrimitiveSpec.mul_exact
      p.y (p.z⁻¹ * p.z⁻¹)
    rw [hmulX, bind_tc_ok, hmulY, bind_tc_ok]
    have hmulYFinal := CurveFieldPrimitiveSpec.mul_exact
      (p.y * (p.z⁻¹ * p.z⁻¹)) p.z⁻¹
    rw [hmulYFinal, bind_tc_ok]
    rw [p.toAffine_of_z_ne_zeroRaw hzraw]
    change
      ok
        ({
          x := (p.x * (p.z⁻¹ * p.z⁻¹)).1
          y := ((p.y * (p.z⁻¹ * p.z⁻¹)) * p.z⁻¹).1
          infinity := false
        } : group.AffinePoint) =
      ok
        ({
          x := p.normalizedX.1
          y := p.normalizedY.1
          infinity := false
        } : group.AffinePoint)
    have hx :
        (p.x * (p.z⁻¹ * p.z⁻¹)).1 = p.normalizedX.1 := by
      apply congrArg Subtype.val
      apply decodeRep_injective
      simp [normalizedX, div_eq_mul_inv, pow_two]
    have hy :
        ((p.y * (p.z⁻¹ * p.z⁻¹)) * p.z⁻¹).1 = p.normalizedY.1 := by
      apply congrArg Subtype.val
      apply decodeRep_injective
      simp [normalizedY, div_eq_mul_inv, pow_succ]
      ring
    rw [hx, hy]

#print axioms projective_to_affine_exact

end

end Secp256r1.CurveToAffineSpec
