import Secp256r1.SquareSpec
import Secp256r1.CurveGeneratedOperationSpec
import Secp256r1.CurveBaseChangeEquiv

/-!
# End-to-end operational curve theorem

This file keeps the earlier carrier identification, then closes the stronger
operational boundary: the source addition on the semantic projective quotient
is the lift of the Aeneas-generated Rust evaluator, and the resulting additive
group is additively equivalent to Mathlib's standard P-256 point group over
`ZMod P`.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveImplementationProof

open CanonicalField P256Curve CurveRepresentations
open CurveOperationalQuotient CurveGeneratedOperationSpec
open CurveBaseChangeEquiv

noncomputable section

local instance : DecidableEq Rep := Classical.decEq _

/-- The concrete translated curve carrier is exactly standard P-256 over
`ZMod p`; it is elliptic; and its canonical affine representation and semantic
Jacobian quotient are exactly Mathlib's affine and Jacobian point types.

There are no theorem premises.  Representation validity is carried by the two
subtypes themselves, rather than postulated as an axiom. -/
theorem rustCurveCarrierIsMathlibP256 :
    W.map decodeRingEquiv.toRingHom = standardWF ∧
    W.IsElliptic ∧
    Nonempty (AffineRep ≃ W.toAffine.Point) ∧
    Nonempty (ProjectiveRep.SemanticQuotient ≃ W.toJacobian.Point) :=
  ⟨W_map_decodeRingEquiv, inferInstance,
    ⟨AffineRep.equivMathlib⟩, ⟨ProjectiveRep.quotientEquivJacobian⟩⟩

/-- The exact Aeneas-generated identity and generator constructors land in the
proved representations and denote Mathlib's zero and standard P-256
generator. -/
theorem generatedIdentityAndGeneratorExact :
    group.verification_affine_identity = ok AffineRep.identity.1 ∧
    group.verification_affine_generator = ok AffineRep.generatorRep.1 ∧
    AffineRep.identity.toMathlib = 0 ∧
    AffineRep.generatorRep.toMathlib = P256Curve.generator ∧
    group.verification_projective_identity = ok ProjectiveRep.identity.1 ∧
    group.verification_projective_generator = ok ProjectiveRep.generatorRep.1 ∧
    ProjectiveRep.identity.toAffine = 0 ∧
    ProjectiveRep.generatorRep.toAffine = P256Curve.generator :=
  ⟨AffineRep.verification_identity_exact,
    AffineRep.verification_generator_exact,
    AffineRep.toMathlib_identity,
    AffineRep.toMathlib_generatorRep,
    ProjectiveRep.verification_identity_exact,
    ProjectiveRep.verification_generator_exact,
    ProjectiveRep.toAffine_identity,
    ProjectiveRep.toAffine_generatorRep⟩

/-! ## Operational group law -/

/-- The optimized square routine called by the translated curve formula is
exactly multiplication by itself on every canonical field representative. -/
theorem generatedSquareExact :
    CurveGeneratedFormulaSpec.SquareExact :=
  SquareRefinement.field_square_eq_rep

/-- Unconditional execution, closure, and semantic-correctness specification
for the translated Rust projective addition routine. -/
noncomputable def generatedAddSpec : GeneratedAddSpec :=
  generatedAddSpec_of_square generatedSquareExact

/-- The additive group structure whose addition is definitionally the
quotient lift of `group.verification_add`. -/
noncomputable instance operationalAddCommGroup :
    AddCommGroup ProjectiveRep.SemanticQuotient :=
  generatedAddSpec.addCommGroup

/-- On well-formed representatives, the actual translated addition evaluator
terminates with the representative used by the quotient operation. -/
theorem generatedAddExact (p q : ProjectiveRep) :
    group.verification_add p.1 q.1 =
      ok (generatedAddSpec.repAdd p q).1 :=
  generatedAddSpec.repAdd_run p q

/-- Addition of representative classes is literally the class returned by
the translated Rust evaluator. -/
theorem quotient_add_mk (p q : ProjectiveRep) :
    (Quotient.mk ProjectiveRep.semanticSetoid p :
        ProjectiveRep.SemanticQuotient) +
      Quotient.mk ProjectiveRep.semanticSetoid q =
        Quotient.mk ProjectiveRep.semanticSetoid
          (generatedAddSpec.repAdd p q) :=
  generatedAddSpec.addCommGroup_add_mk p q

/-- The analogous exactness and semantic theorem for the translated doubling
entry point. -/
theorem generatedDoubleExact (p : ProjectiveRep) :
    group.verification_double p.1 =
        ok (CurveFormulaSemantics.modelDouble p).1 ∧
      (CurveFormulaSemantics.modelDouble p).toAffine =
        p.toAffine + p.toAffine := by
  constructor
  · rw [CurveGeneratedFormulaSpec.verification_double_eq_rawDoubleModel
      generatedSquareExact p,
      ← CurveGeneratedOperationSpec.modelDouble_raw]
  · exact CurveFormulaSemantics.modelDouble_toAffine p

/-- The operational Rust quotient is additively isomorphic to Mathlib's
standard affine P-256 point group over `ZMod P`. -/
noncomputable def rustPointAddEquivStandardAffine :
    ProjectiveRep.SemanticQuotient ≃+ standardWF.toAffine.Point :=
  generatedAddSpec.addEquivAffine.trans affinePointAddEquivStandard

/-- The same operational source group is additively isomorphic to Mathlib's
standard Jacobian P-256 point group over `ZMod P`. -/
noncomputable def rustPointAddEquivStandardJacobian :
    ProjectiveRep.SemanticQuotient ≃+ standardWF.toJacobian.Point :=
  generatedAddSpec.addEquivJacobian.trans jacobianPointAddEquivStandard

#print axioms rustCurveCarrierIsMathlibP256
#print axioms generatedIdentityAndGeneratorExact
#print axioms generatedSquareExact
#print axioms generatedAddSpec
#print axioms generatedAddExact
#print axioms quotient_add_mk
#print axioms generatedDoubleExact
#print axioms rustPointAddEquivStandardAffine
#print axioms rustPointAddEquivStandardJacobian

end

end Secp256r1.CurveImplementationProof
