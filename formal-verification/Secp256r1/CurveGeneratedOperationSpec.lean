import Secp256r1.CurveFormulaSemantics

/-!
# Operational refinement of translated P-256 addition

This is the final bridge between the generated evaluator and the semantic
quotient. `CurveGeneratedFormulaSpec` proves the raw branch-for-branch
execution theorem; `CurveFormulaSemantics` proves that the same model is
well-formed and denotes Mathlib addition. The only parameter below is the
optimized field-square theorem, discharged by `SquareSpec.lean`.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveGeneratedOperationSpec

open CanonicalField CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveGeneratedFormulaSpec CurveFormulaSemantics
open CurveOperationalQuotient

noncomputable section

local instance : DecidableEq Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep

/-- The semantic doubling model has exactly the raw structure returned by the
branch model used in the generated evaluator proof. -/
theorem modelDouble_raw (p : RPoint) :
    (modelDouble p).1 = rawDoubleModel p := by
  by_cases hz : p.z = 0
  · simp [modelDouble, rawDoubleModel, hz, ProjectiveRep.identity]
  · by_cases hy : p.y = 0
    · simp [modelDouble, rawDoubleModel, hz, hy, ProjectiveRep.identity]
    · simp [modelDouble, rawDoubleModel, hz, hy, doubledPoint,
        pointOfCoords, pointOfXYZ, rawOfCoords]

/-- The semantic full-add model has exactly the raw structure returned by the
branch model used in the generated evaluator proof. -/
theorem modelAdd_raw (p q : RPoint) :
    (modelAdd p q).1 = rawAddModel p q := by
  by_cases hpz : p.z = 0
  · simp [modelAdd, rawAddModel, hpz]
  · by_cases hqz : q.z = 0
    · simp [modelAdd, rawAddModel, hpz, hqz]
    · by_cases hu : addU1 p q = addU2 p q
      · by_cases hs : addS1 p q = addS2 p q
        · simp [modelAdd, rawAddModel, hpz, hqz, hu, hs, modelDouble_raw]
        · simp [modelAdd, rawAddModel, hpz, hqz, hu, hs,
            ProjectiveRep.identity]
      · simp [modelAdd, rawAddModel, hpz, hqz, hu, addedPoint,
          pointOfCoords, pointOfXYZ, rawOfCoords]

/-- The generated evaluator succeeds with the raw value underlying the
semantic model. -/
theorem verification_add_eq_model (hsquare : SquareExact) (p q : RPoint) :
    group.verification_add p.1 q.1 = ok (modelAdd p q).1 := by
  rw [verification_add_eq_rawAddModel hsquare p q, modelAdd_raw]

theorem generatedAddRaw_eq_model (hsquare : SquareExact) (p q : RPoint) :
    generatedAddRaw p q = (modelAdd p q).1 := by
  have hrun := verification_add_eq_model hsquare p q
  simp [generatedAddRaw, hrun]

theorem generatedAddRaw_wellFormed (hsquare : SquareExact) (p q : RPoint) :
    ProjectiveWellFormed (generatedAddRaw p q) := by
  rw [generatedAddRaw_eq_model hsquare p q]
  exact (modelAdd p q).2

/-- Under exactness of the optimized square primitive, translated Rust
addition satisfies the fixed-evaluator specification used to install the
quotient group law. There are no assumptions about curve addition here: the
operation being lifted is `group.verification_add` itself. -/
theorem generatedAddSpec_of_square (hsquare : SquareExact) :
    CurveOperationalQuotient.GeneratedAddSpec := by
  refine
    { run := ?_
      wellFormed := ?_
      semantics := ?_ }
  · intro p q
    have hrun := verification_add_eq_model hsquare p q
    rw [generatedAddRaw_eq_model hsquare p q]
    exact hrun
  · intro p q
    exact generatedAddRaw_wellFormed hsquare p q
  · intro p q
    have hraw := generatedAddRaw_eq_model hsquare p q
    have heq :
        (show RPoint from
          ⟨generatedAddRaw p q,
            generatedAddRaw_wellFormed hsquare p q⟩) =
          modelAdd p q :=
      Subtype.ext hraw
    rw [heq]
    exact modelAdd_toAffine p q

#print axioms generatedAddSpec_of_square

end

end Secp256r1.CurveGeneratedOperationSpec
