import Secp256r1.CurveGeneratedOperationSpec

/-!
# Operational correctness of translated mixed P-256 addition

This module proves the Aeneas-generated `ProjectivePoint::add_mixed`
evaluator correct on canonical, well-formed projective and affine inputs.
The proof embeds the affine input at Jacobian `Z = 1` and identifies every
branch and output coordinate with the already-verified full-addition model.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveMixedAddSpec

open FieldQuotient CanonicalField P256Curve CurveRepresentations CurveFormulaSpec
open CurveRepresentations.ProjectiveRep
open CurveGeneratedFormulaSpec CurveFormulaSemantics

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

local instance : DecidableEq Rep := Classical.decEq _

local notation3 "x" => (0 : Fin 3)
local notation3 "y" => (1 : Fin 3)
local notation3 "z" => (2 : Fin 3)

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev APoint := CurveRepresentations.AffineRep

/-- Embed a canonical affine Rust representation into the canonical
projective representation.  Infinity becomes the exact Rust projective
sentinel; a finite point is embedded at `Z = 1`. -/
def affineProjective (a : APoint) : RPoint :=
  if h : a.1.infinity = true then
    ProjectiveRep.identity
  else
    ⟨group.ProjectivePoint.mk a.1.x a.1.y oneRaw, by
      refine ⟨a.x_canonical, a.y_canonical, oneRaw_canonical,
        Or.inr ⟨oneRaw_ne_zeroRaw, ?_⟩⟩
      change W.toJacobian.Equation ![a.x, a.y, oneFieldRep]
      rw [oneFieldRep_eq_one, WeierstrassCurve.Jacobian.equation_some]
      exact a.equation_of_not_infinity h⟩

theorem affineProjective_of_infinity (a : APoint)
    (h : a.1.infinity = true) :
    affineProjective a = ProjectiveRep.identity := by
  simp [affineProjective, h]

theorem affineProjective_of_finite (a : APoint)
    (h : a.1.infinity = false) :
    (affineProjective a).1 =
      group.ProjectivePoint.mk a.1.x a.1.y oneRaw := by
  simp [affineProjective, h]

theorem affineProjective_z_of_finite (a : APoint)
    (h : a.1.infinity = false) :
    (affineProjective a).z = 1 := by
  apply Subtype.ext
  change (affineProjective a).1.z = (1 : Rep).1
  rw [affineProjective_of_finite a h]
  exact congrArg Subtype.val oneFieldRep_eq_one

theorem affineProjective_x_of_finite (a : APoint)
    (h : a.1.infinity = false) :
    (affineProjective a).x = a.x := by
  apply Subtype.ext
  change (affineProjective a).1.x = a.1.x
  rw [affineProjective_of_finite a h]

theorem affineProjective_y_of_finite (a : APoint)
    (h : a.1.infinity = false) :
    (affineProjective a).y = a.y := by
  apply Subtype.ext
  change (affineProjective a).1.y = a.1.y
  rw [affineProjective_of_finite a h]

theorem affineProjective_eq_ofAffine (a : APoint) :
    affineProjective a = ProjectiveRep.ofAffine a.toMathlib := by
  by_cases h : a.1.infinity = true
  · rw [affineProjective_of_infinity a h,
      a.toMathlib_of_infinity h]
    rfl
  · have hf : a.1.infinity = false := Bool.eq_false_of_not_eq_true h
    apply Subtype.ext
    rw [affineProjective_of_finite a hf, a.toMathlib_of_finite hf]
    rfl

theorem affineProjective_toAffine (a : APoint) :
    (affineProjective a).toAffine = a.toMathlib := by
  rw [affineProjective_eq_ofAffine,
    ProjectiveRep.toAffine_ofAffine]

/-- The weighted affine `X` used by the translated mixed-add routine. -/
def mixedU2 (p : RPoint) (a : APoint) : Rep := a.x * p.z ^ 2

/-- The weighted affine `Y` used by the translated mixed-add routine. -/
def mixedS2 (p : RPoint) (a : APoint) : Rep := a.y * p.z * p.z ^ 2

/-- Twice the `Y` difference tested by the translated routine. -/
def mixedSlopeNum (p : RPoint) (a : APoint) : Rep :=
  2 * (mixedS2 p a - p.y)

/-- Exact branch structure and raw output of translated mixed addition. -/
def rawMixedAddModel (p : RPoint) (a : APoint) : group.ProjectivePoint :=
  if a.1.infinity = true then
    p.1
  else if p.z = 0 then
    (affineProjective a).1
  else if mixedU2 p a = p.x then
    if mixedSlopeNum p a = 0 then rawDoubleModel p
    else rustProjectiveIdentity
  else
    rawOfCoords (rustAddCoords p.coords (affineProjective a).coords)

theorem verification_add_mixed_eq_rawMixedAddModel
    (hsquare : SquareExact) (p : RPoint) (a : APoint) :
    group.verification_add_mixed p.1 a.1 = ok (rawMixedAddModel p a) := by
  change (∀ b : Rep,
    field.FieldElement.square b.1 = ok ((b * b).1)) at hsquare
  unfold group.verification_add_mixed group.ProjectivePoint.add_mixed
  by_cases hainf : a.1.infinity = true
  · simp [hainf, rawMixedAddModel]
  · have haf : a.1.infinity = false := Bool.eq_false_of_not_eq_true hainf
    simp only [haf, Bool.false_eq_true, if_false]
    unfold group.ProjectivePoint.is_identity
    have hpzrun : field.FieldElement.is_zero p.1.z =
        ok (decide (p.z = 0)) := by
      simpa only [ProjectiveRep.z] using CurveFieldPrimitiveSpec.isZero_exact p.z
    rw [hpzrun]
    by_cases hpz : p.z = 0
    · have hpraw : p.1 = rustProjectiveIdentity :=
        p.eq_identity_of_z_eq_zeroRaw
          ((CurveFormulaSemantics.z_eq_zero_iff_raw p).1 hpz)
      simp [hpz, rawMixedAddModel, haf, affineProjective,
        group.AffinePoint.to_projective, generated_projective_identity,
        hpraw, oneRaw]
    · simp only [hpz, decide_false]
      have hsz : field.FieldElement.square p.1.z =
          ok ((p.z * p.z).1) := by
        simpa only [ProjectiveRep.z] using hsquare p.z
      have hu2run :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            a.1.x (p.z * p.z).1 = ok ((a.x * (p.z * p.z)).1) := by
        simpa only [AffineRep.x] using
          CurveFieldPrimitiveSpec.mul_exact a.x (p.z * p.z)
      have hs2arun :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            a.1.y p.1.z = ok ((a.y * p.z).1) := by
        simpa only [AffineRep.y, ProjectiveRep.z] using
          CurveFieldPrimitiveSpec.mul_exact a.y p.z
      have hs2run :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            (a.y * p.z).1 (p.z * p.z).1 =
              ok (((a.y * p.z) * (p.z * p.z)).1) :=
        CurveFieldPrimitiveSpec.mul_exact (a.y * p.z) (p.z * p.z)
      have hhrun :
          field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub
            (a.x * (p.z * p.z)).1 p.1.x =
              ok ((a.x * (p.z * p.z) - p.x).1) := by
        simpa only [ProjectiveRep.x] using
          CurveFieldPrimitiveSpec.sub_exact (a.x * (p.z * p.z)) p.x
      have hdyrun :
          field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub
            ((a.y * p.z) * (p.z * p.z)).1 p.1.y =
              ok (((a.y * p.z) * (p.z * p.z) - p.y).1) := by
        simpa only [ProjectiveRep.y] using
          CurveFieldPrimitiveSpec.sub_exact
            ((a.y * p.z) * (p.z * p.z)) p.y
      have hsloperun :
          group.double (((a.y * p.z) * (p.z * p.z) - p.y).1) =
            ok ((((a.y * p.z) * (p.z * p.z) - p.y) +
              ((a.y * p.z) * (p.z * p.z) - p.y)).1) :=
        CurveFieldPrimitiveSpec.double_exact
          ((a.y * p.z) * (p.z * p.z) - p.y)
      have hmulx (b : Rep) :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.1.x b.1 = ok ((p.x * b).1) := by
        simpa only [ProjectiveRep.x] using
          CurveFieldPrimitiveSpec.mul_exact p.x b
      have hmuly (b : Rep) :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.1.y b.1 = ok ((p.y * b).1) := by
        simpa only [ProjectiveRep.y] using
          CurveFieldPrimitiveSpec.mul_exact p.y b
      have haddz (b : Rep) :
          field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
            p.1.z b.1 = ok ((p.z + b).1) := by
        simpa only [ProjectiveRep.z] using
          CurveFieldPrimitiveSpec.add_exact p.z b
      simp only [hsz, hu2run, hs2arun, hs2run, hhrun, hdyrun,
        hsloperun,
        CurveFieldPrimitiveSpec.isZero_exact,
        bind_tc_ok, Bool.false_eq_true, if_false]
      by_cases hu : mixedU2 p a = p.x
      · have hu0 : a.x * (p.z * p.z) = p.x := by
          simpa [mixedU2, pow_two] using hu
        simp only [hu0]
        by_cases hs : mixedSlopeNum p a = 0
        · have hs0 :
              (a.y * p.z * (p.z * p.z) - p.y) +
                  (a.y * p.z * (p.z * p.z) - p.y) = 0 := by
            simpa [mixedSlopeNum, mixedS2, pow_two, two_mul] using hs
          simp [hs0, rawMixedAddModel, haf, hpz, hu, hs,
            projective_double_eq_rawDoubleModel hsquare p]
        · have hs0 :
              (a.y * p.z * (p.z * p.z) - p.y) +
                  (a.y * p.z * (p.z * p.z) - p.y) ≠ 0 := by
            simpa [mixedSlopeNum, mixedS2, pow_two, two_mul] using hs
          simp [hs0, rawMixedAddModel, haf, hpz, hu, hs,
            generated_projective_identity]
      · have hu0 : a.x * (p.z * p.z) ≠ p.x := by
          simpa [mixedU2, pow_two] using hu
        have hhne0 : a.x * (p.z * p.z) - p.x ≠ 0 :=
          sub_ne_zero.mpr hu0
        simp only [hhne0]
        simp only [hsquare, hmulx, hmuly, haddz,
          CurveFieldPrimitiveSpec.sub_exact,
          CurveFieldPrimitiveSpec.mul_exact,
          CurveFieldPrimitiveSpec.double_exact,
          bind_tc_ok]
        simp only [rawMixedAddModel, haf, hpz, hu, if_false]
        simp only [rawOfCoords, rustAddCoords, ProjectiveRep.coords,
          affineProjective_x_of_finite a haf,
          affineProjective_y_of_finite a haf,
          affineProjective_z_of_finite a haf]
        ring_nf
        simp

/-- The specialized mixed-add raw model is exactly the full-add semantic
model after embedding the affine input at `Z = 1`. -/
theorem rawMixedAddModel_eq_modelAdd_raw (p : RPoint) (a : APoint) :
    rawMixedAddModel p a = (modelAdd p (affineProjective a)).1 := by
  by_cases hainf : a.1.infinity = true
  · have hq : affineProjective a = ProjectiveRep.identity :=
      affineProjective_of_infinity a hainf
    have hiz : ProjectiveRep.identity.z = 0 := by
      change zeroFieldRep = 0
      exact zeroFieldRep_eq_zero
    by_cases hpz : p.z = 0
    · have hp : p = ProjectiveRep.identity := by
        apply Subtype.ext
        exact p.eq_identity_of_z_eq_zeroRaw
          ((z_eq_zero_iff_raw p).1 hpz)
      subst p
      simp [rawMixedAddModel, modelAdd, hainf, hq, hiz]
    · simp [rawMixedAddModel, modelAdd, hainf, hq, hpz, hiz]
  · have haf : a.1.infinity = false := Bool.eq_false_of_not_eq_true hainf
    have hqz : (affineProjective a).z = 1 :=
      affineProjective_z_of_finite a haf
    have hqz0 : (affineProjective a).z ≠ 0 := hqz.symm ▸ one_ne_zero
    by_cases hpz : p.z = 0
    · simp [rawMixedAddModel, modelAdd, hainf, hpz]
    · have hu1 : addU1 p (affineProjective a) = p.x := by
        simp [addU1, hqz]
      have hu2 : addU2 p (affineProjective a) = mixedU2 p a := by
        rw [addU2, mixedU2, affineProjective_x_of_finite a haf]
      have hs1 : addS1 p (affineProjective a) = p.y := by
        simp [addS1, hqz]
      have hs2 : addS2 p (affineProjective a) = mixedS2 p a := by
        rw [addS2, mixedS2, affineProjective_y_of_finite a haf]
      by_cases hu : mixedU2 p a = p.x
      · have hu' : addU1 p (affineProjective a) =
            addU2 p (affineProjective a) := by rw [hu1, hu2, hu]
        have htwo : (2 : Rep) ≠ 0 := by
          intro h
          have hd := congrArg decodeRep h
          have hd' : (2 : F) = 0 := by simpa using hd
          have hv := congrArg ZMod.val hd'
          rw [ZMod.val_ofNat_of_lt (n := P) (a := 2) (by norm_num [P]),
            ZMod.val_zero] at hv
          norm_num at hv
        have hslope : mixedSlopeNum p a = 0 ↔ mixedS2 p a = p.y := by
          rw [mixedSlopeNum, mul_eq_zero]
          simp [htwo, sub_eq_zero]
        by_cases hs : mixedSlopeNum p a = 0
        · have hs' : addS1 p (affineProjective a) =
              addS2 p (affineProjective a) := by
            rw [hs1, hs2, (hslope.mp hs)]
          simp [rawMixedAddModel, modelAdd, hainf, hpz, hu, hs,
            hqz0, hu', hs', CurveGeneratedOperationSpec.modelDouble_raw]
        · have hsne : mixedS2 p a ≠ p.y :=
            fun h => hs (hslope.mpr h)
          have hs' : addS1 p (affineProjective a) ≠
              addS2 p (affineProjective a) := by
            rw [hs1, hs2]
            exact Ne.symm hsne
          simp [rawMixedAddModel, modelAdd, hainf, hpz, hu, hs,
            hqz0, hu', hs', ProjectiveRep.identity]
      · have hu' : addU1 p (affineProjective a) ≠
            addU2 p (affineProjective a) := by
          rw [hu1, hu2]
          exact Ne.symm hu
        simp only [rawMixedAddModel, hainf, if_false, hpz, hu,
          modelAdd, hqz0, hu', addedPoint, pointOfCoords, pointOfXYZ]
        rfl

/-- The generated mixed-add evaluator terminates with the raw value
underlying the semantic full-add specialization. -/
theorem verification_add_mixed_eq_model
    (hsquare : SquareExact) (p : RPoint) (a : APoint) :
    group.verification_add_mixed p.1 a.1 =
      ok (modelAdd p (affineProjective a)).1 := by
  rw [verification_add_mixed_eq_rawMixedAddModel hsquare p a,
    rawMixedAddModel_eq_modelAdd_raw]

/-- Closure of translated mixed addition on canonical on-curve inputs. -/
theorem verification_add_mixed_wellFormed
    (hsquare : SquareExact) (p : RPoint) (a : APoint) :
    ∃ out, group.verification_add_mixed p.1 a.1 = ok out ∧
      ProjectiveWellFormed out := by
  refine ⟨(modelAdd p (affineProjective a)).1,
    verification_add_mixed_eq_model hsquare p a, ?_⟩
  exact (modelAdd p (affineProjective a)).2

/-- The result returned by translated mixed addition denotes Mathlib point
addition.  This theorem simultaneously records termination, closure, and the
semantic equality for the actual generated evaluator. -/
theorem verification_add_mixed_correct
    (hsquare : SquareExact) (p : RPoint) (a : APoint) :
    ∃ out, ∃ hout : ProjectiveWellFormed out,
      group.verification_add_mixed p.1 a.1 = ok out ∧
      (show RPoint from ⟨out, hout⟩).toAffine =
        p.toAffine + a.toMathlib := by
  refine ⟨(modelAdd p (affineProjective a)).1,
    (modelAdd p (affineProjective a)).2,
    verification_add_mixed_eq_model hsquare p a, ?_⟩
  rw [modelAdd_toAffine, affineProjective_toAffine]

/-- The same result stated directly at the translated Rust method entry
point, without the verification forwarding wrapper. -/
theorem projective_add_mixed_correct
    (hsquare : SquareExact) (p : RPoint) (a : APoint) :
    ∃ out, ∃ hout : ProjectiveWellFormed out,
      group.ProjectivePoint.add_mixed p.1 a.1 = ok out ∧
      (show RPoint from ⟨out, hout⟩).toAffine =
        p.toAffine + a.toMathlib := by
  simpa only [group.verification_add_mixed] using
    verification_add_mixed_correct hsquare p a

#print axioms verification_add_mixed_correct
#print axioms projective_add_mixed_correct

end

end Secp256r1.CurveMixedAddSpec
