import Secp256r1.CurveFormulaSpec
import Secp256r1.CurveFieldPrimitiveSpec

/-!
# Execution boundary for translated Jacobian formulae

This module unfolds the Aeneas-generated `group.rs` evaluator and identifies
its raw outputs with the algebraic coordinate formulae.  The optimized field
square theorem is kept as an explicit parameter until `SquareSpec.lean`
discharges it.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveGeneratedFormulaSpec

open CanonicalField P256Curve CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveFormulaSpec CurveFieldPrimitiveSpec

noncomputable section

set_option maxRecDepth 65536

local instance : DecidableEq Rep := Classical.decEq _

/-- Put canonical field coordinates back into the generated raw Rust struct. -/
def rawOfCoords (P : Fin 3 → Rep) : group.ProjectivePoint :=
  { x := (P 0).1, y := (P 1).1, z := (P 2).1 }

/-- The raw branch structure of the translated doubling routine. -/
def rawDoubleModel (p : ProjectiveRep) : group.ProjectivePoint :=
  if p.z = 0 then
    rustProjectiveIdentity
  else if p.y = 0 then
    rustProjectiveIdentity
  else
    rawOfCoords (rustDoubleCoords p.coords)

/-- Exactness assumption for the one field primitive not covered by the
already-completed ring-operation refinement. -/
def SquareExact : Prop :=
  ∀ a : Rep, field.FieldElement.square a.1 = ok ((a * a).1)

theorem verification_double_eq_rawDoubleModel
    (hsquare : SquareExact) (p : ProjectiveRep) :
    group.verification_double p.1 = ok (rawDoubleModel p) := by
  change (∀ a : Rep,
    field.FieldElement.square a.1 = ok ((a * a).1)) at hsquare
  unfold group.verification_double group.ProjectivePoint.double
  unfold group.ProjectivePoint.is_identity
  have hzrun : field.FieldElement.is_zero p.1.z =
      ok (decide (p.z = 0)) := by
    simpa only [ProjectiveRep.z] using isZero_exact p.z
  rw [hzrun]
  by_cases hz : p.z = 0
  · simp [hz, rawDoubleModel, generated_projective_identity]
  · simp only [hz, decide_false]
    have hyrun : field.FieldElement.is_zero p.1.y =
        ok (decide (p.y = 0)) := by
      simpa only [ProjectiveRep.y] using isZero_exact p.y
    rw [hyrun]
    by_cases hy : p.y = 0
    · simp [hy, rawDoubleModel, hz, generated_projective_identity]
    · simp only [hy, decide_false]
      have hsx : field.FieldElement.square p.1.x =
          ok ((p.x * p.x).1) := by
        simpa only [ProjectiveRep.x] using hsquare p.x
      have hsy : field.FieldElement.square p.1.y =
          ok ((p.y * p.y).1) := by
        simpa only [ProjectiveRep.y] using hsquare p.y
      have hsz : field.FieldElement.square p.1.z =
          ok ((p.z * p.z).1) := by
        simpa only [ProjectiveRep.z] using hsquare p.z
      have haxy :
          field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
            p.1.x (p.y * p.y).1 = ok ((p.x + p.y * p.y).1) := by
        simpa only [ProjectiveRep.x] using add_exact p.x (p.y * p.y)
      have hayz :
          field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
            p.1.y p.1.z = ok ((p.y + p.z).1) := by
        simpa only [ProjectiveRep.y, ProjectiveRep.z] using add_exact p.y p.z
      simp only [hsx, hsy, hsz, haxy, hayz, hsquare, sub_exact,
        mul_exact, double_exact, triple_exact, bind_tc_ok,
        Bool.false_eq_true, if_false]
      simp only [rawDoubleModel, hz, hy, if_false, rawOfCoords,
        rustDoubleCoords, coords]
      ring_nf
      simp

theorem projective_double_eq_rawDoubleModel
    (hsquare : SquareExact) (p : ProjectiveRep) :
    group.ProjectivePoint.double p.1 = ok (rawDoubleModel p) := by
  simpa only [group.verification_double] using
    verification_double_eq_rawDoubleModel hsquare p

def addU1 (p q : ProjectiveRep) : Rep := p.x * q.z ^ 2
def addU2 (p q : ProjectiveRep) : Rep := q.x * p.z ^ 2
def addS1 (p q : ProjectiveRep) : Rep := p.y * q.z * q.z ^ 2
def addS2 (p q : ProjectiveRep) : Rep := q.y * p.z * p.z ^ 2

/-- The exact branch structure and algebraic output of translated full
projective addition. -/
def rawAddModel (p q : ProjectiveRep) : group.ProjectivePoint :=
  if p.z = 0 then
    q.1
  else if q.z = 0 then
    p.1
  else if addU1 p q = addU2 p q then
    if addS1 p q = addS2 p q then rawDoubleModel p
    else rustProjectiveIdentity
  else
    rawOfCoords (rustAddCoords p.coords q.coords)

theorem verification_add_eq_rawAddModel
    (hsquare : SquareExact) (p q : ProjectiveRep) :
    group.verification_add p.1 q.1 = ok (rawAddModel p q) := by
  change (∀ a : Rep,
    field.FieldElement.square a.1 = ok ((a * a).1)) at hsquare
  unfold group.verification_add
  unfold
    group.ProjectivePoint.Insts.CoreOpsArithAddProjectivePointProjectivePoint.add
  unfold group.ProjectivePoint.is_identity
  have hpzrun : field.FieldElement.is_zero p.1.z =
      ok (decide (p.z = 0)) := by
    simpa only [ProjectiveRep.z] using isZero_exact p.z
  have hqzrun : field.FieldElement.is_zero q.1.z =
      ok (decide (q.z = 0)) := by
    simpa only [ProjectiveRep.z] using isZero_exact q.z
  rw [hpzrun]
  by_cases hpz : p.z = 0
  · simp [hpz, rawAddModel]
  · simp only [hpz, decide_false]
    rw [hqzrun]
    by_cases hqz : q.z = 0
    · simp [hqz, rawAddModel, hpz]
    · simp only [hqz, decide_false]
      have hspz : field.FieldElement.square p.1.z =
          ok ((p.z * p.z).1) := by
        simpa only [ProjectiveRep.z] using hsquare p.z
      have hsqz : field.FieldElement.square q.1.z =
          ok ((q.z * q.z).1) := by
        simpa only [ProjectiveRep.z] using hsquare q.z
      have hu1run :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.1.x (q.z * q.z).1 = ok ((p.x * (q.z * q.z)).1) := by
        simpa only [ProjectiveRep.x] using mul_exact p.x (q.z * q.z)
      have hu2run :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            q.1.x (p.z * p.z).1 = ok ((q.x * (p.z * p.z)).1) := by
        simpa only [ProjectiveRep.x] using mul_exact q.x (p.z * p.z)
      have hs1arun :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            p.1.y q.1.z = ok ((p.y * q.z).1) := by
        simpa only [ProjectiveRep.y, ProjectiveRep.z] using mul_exact p.y q.z
      have hs2arun :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
            q.1.y p.1.z = ok ((q.y * p.z).1) := by
        simpa only [ProjectiveRep.y, ProjectiveRep.z] using mul_exact q.y p.z
      have hpzqzrun :
          field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
            p.1.z q.1.z = ok ((p.z + q.z).1) := by
        simpa only [ProjectiveRep.z] using add_exact p.z q.z
      simp only [hspz, hsqz, hu1run, hu2run, hs1arun, hs2arun,
        hpzqzrun, hsquare, sub_exact, mul_exact, double_exact,
        eq_exact, bind_tc_ok, Bool.false_eq_true, if_false]
      by_cases hu : addU1 p q = addU2 p q
      · have hu0 : p.x * (q.z * q.z) = q.x * (p.z * p.z) := by
          simpa [addU1, addU2, pow_two] using hu
        have huPow : p.x * q.z ^ 2 = q.x * p.z ^ 2 := by
          simpa [pow_two] using hu0
        by_cases hs : addS1 p q = addS2 p q
        · have hs0 :
              p.y * q.z * (q.z * q.z) = q.y * p.z * (p.z * p.z) := by
            simpa [addS1, addS2, pow_two] using hs
          have hsPow : p.y * q.z * q.z ^ 2 = q.y * p.z * p.z ^ 2 := by
            simpa [pow_two] using hs0
          simp [hu0, huPow, hs0, hsPow, rawAddModel, hpz, hqz,
            addU1, addU2,
            addS1, addS2, projective_double_eq_rawDoubleModel hsquare p]
        · have hs0 :
              p.y * q.z * (q.z * q.z) ≠ q.y * p.z * (p.z * p.z) := by
            simpa [addS1, addS2, pow_two] using hs
          have hsPow : p.y * q.z * q.z ^ 2 ≠ q.y * p.z * p.z ^ 2 := by
            simpa [pow_two] using hs0
          simp [hu0, huPow, hs0, hsPow, rawAddModel, hpz, hqz,
            addU1, addU2,
            addS1, addS2, generated_projective_identity]
      · have hu0 : p.x * (q.z * q.z) ≠ q.x * (p.z * p.z) := by
          simpa [addU1, addU2, pow_two] using hu
        simp only [hu0, if_false, rawAddModel, hpz, hqz, hu]
        simp only [rawOfCoords, rustAddCoords, coords]
        ring_nf
        simp
        constructor
        · apply congrArg Subtype.val
          ring
        · constructor
          · apply congrArg Subtype.val
            ring
          · apply congrArg Subtype.val
            ring

end

end Secp256r1.CurveGeneratedFormulaSpec
