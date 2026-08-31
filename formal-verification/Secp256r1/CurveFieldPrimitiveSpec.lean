import Secp256r1.ImplementationProof

/-!
# Exact field primitives used by translated curve formulae

The public field refinement is restated here at the internal trait-method
entry points called by the generated `group.rs` definitions.  This keeps the
curve execution proof independent of wrapper unfolding details.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveFieldPrimitiveSpec

open CanonicalField

noncomputable section

local instance : DecidableEq Rep := Classical.decEq _

theorem add_exact (a b : Rep) :
    field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
      a.1 b.1 = ok ((a + b).1) := by
  simpa only [field.verification_add] using
    UnrolledOpsProof.verification_add_eq_rep a b

theorem sub_exact (a b : Rep) :
    field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub
      a.1 b.1 = ok ((a - b).1) := by
  simpa only [field.verification_sub] using
    UnrolledOpsProof.verification_sub_eq_rep a b

theorem mul_exact (a b : Rep) :
    field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
      a.1 b.1 = ok ((a * b).1) := by
  simpa only [field.verification_mul] using
    MulRefinement.verification_mul_eq_rep a b

theorem neg_exact (a : Rep) :
    field.FieldElement.Insts.CoreOpsArithNegFieldElement.neg a.1 =
      ok ((-a).1) := by
  simpa only [field.verification_neg] using
    UnrolledOpsProof.verification_neg_eq_rep a

/-- Exact structural equality on canonical representatives. -/
theorem eq_exact (a b : Rep) :
    field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq a.1 b.1 =
      ok (decide (a = b)) := by
  unfold field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq
  obtain ⟨flag, hrun, hflag⟩ := WP.spec_imp_exists
    (UnrolledOpsProof.array_u64_eq_spec a.1.limbs b.1.limbs)
  have hab : a.1.limbs = b.1.limbs ↔ a = b := by
    rw [← UnrolledOpsProof.fieldElement_eq_iff_limbs]
    exact Subtype.coe_injective.eq_iff
  have hflag' : flag ↔ a = b := hflag.trans hab
  by_cases h : a = b
  · have : flag = true := by simpa using hflag'.mpr h
    subst flag
    simpa [h] using hrun
  · have : flag = false := Bool.eq_false_iff.mpr (fun hf => h (hflag'.mp hf))
    subst flag
    simpa [h] using hrun

/-- Exact zero testing on canonical representatives. -/
theorem isZero_exact (a : Rep) :
    field.FieldElement.is_zero a.1 = ok (decide (a = 0)) := by
  obtain ⟨flag, hrun, hflag⟩ := WP.spec_imp_exists
    (UnrolledOpsProof.is_zero_spec a.1)
  have hraw : FieldQuotient.rawNat a.1 = 0 ↔ a = 0 := by
    constructor
    · intro ha
      apply decodeRep_injective
      rw [decodeRep_zero]
      unfold decodeRep FieldQuotient.decodeRaw
      rw [ha, Nat.cast_zero, zero_mul]
    · intro ha
      subst a
      have hz := FieldQuotient.rawNat_ZERO
      simpa only [← RustRefinesFieldTarget.zeroRep_eq_zero] using hz
  have hflag' : flag ↔ a = 0 := hflag.trans hraw
  by_cases h : a = 0
  · have : flag = true := by simpa using hflag'.mpr h
    subst flag
    simpa [h] using hrun
  · have : flag = false := Bool.eq_false_iff.mpr (fun hf => h (hflag'.mp hf))
    subst flag
    simpa [h] using hrun

/-- Doubling is just two calls to the proved translated field addition. -/
theorem double_exact (a : Rep) :
    group.double a.1 = ok ((a + a).1) := by
  unfold group.double
  exact add_exact a a

/-- Tripling is the exact translated `x + x + x` helper. -/
theorem triple_exact (a : Rep) :
    group.triple a.1 = ok ((a + a + a).1) := by
  unfold group.triple
  rw [add_exact a a]
  exact add_exact (a + a) a

end

end Secp256r1.CurveFieldPrimitiveSpec
