import Secp256r1.ScalarBatchNormalizeSpec
import Secp256r1.ScalarByteLoopSpec
import Secp256r1.ScalarOperationalQuotient

/-!
# End-to-end correctness of translated variable-base scalar multiplication

This module composes the verified table-building, batch-normalization, and
byte-processing stages of the Aeneas evaluator.  The public evaluator accepts
an unreduced big-endian byte array, so the unconditional result is natural
number repeated addition on the operational curve quotient.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.ScalarMulImplementationProof

open CanonicalField CurveRepresentations
open CurveRepresentations.ProjectiveRep
open ScalarEncoding ScalarMulSpec ScalarBatchNormalizeSpec
open ScalarByteLoopSpec ScalarOperationalQuotient

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 100000

local instance : DecidableEq Rep := Classical.decEq _
local instance : Inhabited group.AffinePoint :=
  ⟨group.AffinePoint.IDENTITY⟩

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev APoint := CurveRepresentations.AffineRep
abbrev RQuotient := CurveRepresentations.ProjectiveRep.SemanticQuotient

local instance : Inhabited RPoint := ⟨ProjectiveRep.identity⟩

/-- Packaging a raw table with its well-formedness evidence and then erasing
that evidence is definitionally pointwise equal to the original table. -/
theorem rawProjectiveArray_packageTable
    (table : Array group.ProjectivePoint 16#usize)
    (hwf : RawTableWellFormed table) :
    rawProjectiveArray (packageTable table hwf) = table := by
  apply Subtype.ext
  simp only [rawProjectiveArray, packageTable, List.map_ofFn]
  exact List.ofFn_getElem

/-- Hoare-style end-to-end specification of the actual generated evaluator. -/
theorem verification_mul_scalar_vartime_spec
    (base : RPoint) (scalar : ScalarBytes) :
    group.verification_mul_scalar_vartime base.1 scalar
      ⦃ out => ∃ hout : ProjectiveWellFormed out,
        (show RPoint from ⟨out, hout⟩).toAffine =
          scalarNat scalar • base.toAffine ⦄ := by
  unfold group.verification_mul_scalar_vartime
  unfold group.ProjectivePoint.mul_scalar_vartime
  step as ⟨table, htable⟩
  have htableInit : table = initialTable base := by
    simpa [initialTable] using htable
  subst table
  apply WP.spec_bind
    (table_loop_spec base (initialTable base) 2#usize
      (initialTable_inv base))
  intro table htablePost
  let points : Array RPoint 16#usize :=
    packageTable table htablePost.1
  have hrawPoints : rawProjectiveArray points = table := by
    exact rawProjectiveArray_packageTable table htablePost.1
  rw [← hrawPoints]
  apply WP.spec_bind (batch_normalize_16_spec points)
  intro affineTable hbatchPost
  have haffineTable : AffineTableSpec base affineTable := by
    intro j hj
    have hj16 : j < 16 := by
      simpa [affineTable.property] using hj
    obtain ⟨hout, hsem⟩ := hbatchPost j hj16
    have houtGet : affineTable.val[j]! = affineTable.val[j] :=
      list_getElem!_eq_getElem affineTable.val j hj
    let bangPoint : APoint := ⟨affineTable.val[j]!, hout⟩
    have directWellFormed : AffineWellFormed affineTable.val[j] := by
      rw [← houtGet]
      exact hout
    let directPoint : APoint :=
      ⟨affineTable.val[j], directWellFormed⟩
    have hdirectBang : directPoint = bangPoint := by
      apply Subtype.ext
      exact houtGet.symm
    have hjPoints : j < points.val.length := by
      simpa [points.property] using hj16
    have hpointsGet : points.val[j]! = points.val[j] :=
      list_getElem!_eq_getElem points.val j hjPoints
    refine ⟨directWellFormed, ?_⟩
    change directPoint.toMathlib = j • base.toAffine
    calc
      directPoint.toMathlib = bangPoint.toMathlib := by rw [hdirectBang]
      _ = points.val[j]!.toAffine := hsem
      _ = points.val[j].toAffine := congrArg ProjectiveRep.toAffine hpointsGet
      _ = j • base.toAffine :=
        packageTable_semantics base table htablePost j (by
          simpa [table.property] using hj16)
  rw [generated_projective_identity]
  apply byte_loop_from_prefix scalar base ProjectiveRep.identity affineTable
    haffineTable 0#usize (by norm_num)
  change ProjectiveRep.identity.toAffine =
    prefixNat scalar 0 • base.toAffine
  rw [prefixNat_zero, zero_nsmul, ProjectiveRep.toAffine_identity]

/-- The complete transpiled evaluator terminates on every well-formed input,
returns another well-formed projective encoding, and denotes multiplication
by the unreduced big-endian natural number carried by `scalar`. -/
theorem verification_mul_scalar_vartime_correct
    (base : RPoint) (scalar : ScalarBytes) :
    ∃ out : group.ProjectivePoint,
      group.verification_mul_scalar_vartime base.1 scalar = ok out ∧
      ∃ hout : ProjectiveWellFormed out,
        (show RPoint from ⟨out, hout⟩).toAffine =
          scalarNat scalar • base.toAffine :=
  WP.spec_imp_exists (verification_mul_scalar_vartime_spec base scalar)

/-- Correctness stated directly in terms of the total evaluator projection
used at the operational quotient boundary. -/
theorem generatedScalarRaw_correct (base : RPoint) (scalar : ScalarBytes) :
    group.verification_mul_scalar_vartime base.1 scalar =
        ok (generatedScalarRaw base scalar) ∧
      ∃ hout : ProjectiveWellFormed (generatedScalarRaw base scalar),
        (show RPoint from ⟨generatedScalarRaw base scalar, hout⟩).toAffine =
          scalarNat scalar • base.toAffine := by
  obtain ⟨out, hrun, hout, hsem⟩ :=
    verification_mul_scalar_vartime_correct base scalar
  have hraw : generatedScalarRaw base scalar = out := by
    simp [generatedScalarRaw, hrun]
  constructor
  · simpa [hraw] using hrun
  · rw [hraw]
    exact ⟨hout, hsem⟩

/-- The evaluator-derived scalar multiplication satisfies the abstract
operational boundary without any additional arithmetic assumption. -/
def generatedScalarMulSpec : GeneratedScalarMulSpec where
  run base scalar := (generatedScalarRaw_correct base scalar).1
  wellFormed base scalar :=
    (generatedScalarRaw_correct base scalar).2.choose
  semantics base scalar :=
    (generatedScalarRaw_correct base scalar).2.choose_spec

/-- The representative-level theorem retains the actual Aeneas evaluator on
the left-hand side. -/
theorem generatedScalarMul_evaluator_exact
    (base : RPoint) (scalar : ScalarBytes) :
    group.verification_mul_scalar_vartime base.1 scalar =
      ok (generatedScalarMulSpec.repMul base scalar).1 :=
  generatedScalarMulSpec.repMul_run base scalar

/-- Scalar multiplication on semantic quotient classes, obtained by running
the transpiled Rust evaluator on a representative. -/
def generatedScalarMul (scalar : ScalarBytes) (p : RQuotient) : RQuotient :=
  generatedScalarMulSpec.quotientMul scalar p

/-- The transpiled evaluator is exactly natural-number repeated addition on
the already-verified operational point group. -/
theorem generatedScalarMul_eq_nsmul
    (scalar : ScalarBytes) (p : RQuotient) :
    generatedScalarMul scalar p = scalarNat scalar • p :=
  generatedScalarMulSpec.quotientMul_eq_nsmul scalar p

/-- Unconditional linearity in the point argument. -/
theorem generatedScalarMul_add
    (scalar : ScalarBytes) (p q : RQuotient) :
    generatedScalarMul scalar (p + q) =
      generatedScalarMul scalar p + generatedScalarMul scalar q :=
  generatedScalarMulSpec.quotientMul_add scalar p q

/-- Additivity in the scalar argument when the supplied byte array represents
the exact natural-number sum (so no 256-bit wraparound occurred). -/
theorem generatedScalarMul_add_of_scalarNat_eq
    (a b sum : ScalarBytes)
    (hsum : scalarNat sum = scalarNat a + scalarNat b)
    (p : RQuotient) :
    generatedScalarMul sum p =
      generatedScalarMul a p + generatedScalarMul b p :=
  generatedScalarMulSpec.quotientMul_add_of_scalarNat_eq a b sum hsum p

/-- Multiplicativity/composition in the scalar argument when the supplied
byte array represents the exact natural-number product. -/
theorem generatedScalarMul_comp_of_scalarNat_eq
    (a b product : ScalarBytes)
    (hproduct : scalarNat product = scalarNat a * scalarNat b)
    (p : RQuotient) :
    generatedScalarMul product p =
      generatedScalarMul a (generatedScalarMul b p) :=
  generatedScalarMulSpec.quotientMul_comp_of_scalarNat_eq
    a b product hproduct p

/-! ## Conditional modular bilinearity

These formulations deliberately expose the missing group-exponent theorem.
Taking `N` to be the P-256 group order is sound once `N • p = 0` has been
proved for every point in the operational quotient. -/

/-- Under an explicit exponent bound, evaluator multiplication agrees with
the canonical `ZMod N` scalar action. -/
theorem generatedScalarMul_eq_zmod_smul
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (scalar : ScalarBytes) (p : RQuotient) :
    letI : Module (ZMod N) RQuotient :=
      GeneratedScalarMulSpec.zmodModule N hN
    generatedScalarMul scalar p = (scalarNat scalar : ZMod N) • p :=
  generatedScalarMulSpec.quotientMul_eq_zmod_smul N hN scalar p

/-- Scalar additivity modulo `N`, conditional on the explicit exponent
bound. -/
theorem generatedScalarMul_add_of_zmod_eq
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (a b sum : ScalarBytes)
    (hsum : (scalarNat sum : ZMod N) =
      (scalarNat a : ZMod N) + (scalarNat b : ZMod N))
    (p : RQuotient) :
    generatedScalarMul sum p =
      generatedScalarMul a p + generatedScalarMul b p :=
  generatedScalarMulSpec.quotientMul_add_of_zmod_eq
    N hN a b sum hsum p

/-- Scalar multiplication/composition modulo `N`, conditional on the
explicit exponent bound. -/
theorem generatedScalarMul_comp_of_zmod_eq
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (a b product : ScalarBytes)
    (hproduct : (scalarNat product : ZMod N) =
      (scalarNat a : ZMod N) * (scalarNat b : ZMod N))
    (p : RQuotient) :
    generatedScalarMul product p =
      generatedScalarMul a (generatedScalarMul b p) :=
  generatedScalarMulSpec.quotientMul_comp_of_zmod_eq
    N hN a b product hproduct p

/-- Point additivity in the same explicitly conditional modular interface. -/
theorem generatedScalarMul_add_zmod
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (scalar : ScalarBytes) (p q : RQuotient) :
    generatedScalarMul scalar (p + q) =
      generatedScalarMul scalar p + generatedScalarMul scalar q :=
  generatedScalarMulSpec.quotientMul_add_zmod N hN scalar p q

#print axioms verification_mul_scalar_vartime_correct
#print axioms generatedScalarMul_evaluator_exact
#print axioms generatedScalarMul_eq_nsmul
#print axioms generatedScalarMul_add
#print axioms generatedScalarMul_add_of_scalarNat_eq
#print axioms generatedScalarMul_comp_of_scalarNat_eq
#print axioms generatedScalarMul_eq_zmod_smul
#print axioms generatedScalarMul_add_of_zmod_eq
#print axioms generatedScalarMul_comp_of_zmod_eq
#print axioms generatedScalarMul_add_zmod

end

end Secp256r1.ScalarMulImplementationProof
