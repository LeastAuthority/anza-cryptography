import Secp256r1.ScalarEncoding
import Secp256r1.CurveImplementationProof
import Mathlib.Algebra.Module.ZMod

/-!
# Rust-induced variable-base scalar multiplication on the semantic quotient

This module isolates the operational boundary for the translated
`ProjectivePoint::mul_scalar_vartime` evaluator.  Its byte argument is an
unreduced, big-endian natural number.  Consequently the unconditional source
semantics is natural-number repeated addition.

The final section explains exactly what is additionally required to regard
the byte scalar as an element of `ZMod N`: every point must be annihilated by
`N`.  In particular, this file does not assume that the P-256 curve order
annihilates every point.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.ScalarOperationalQuotient

open CurveRepresentations ScalarEncoding
open CurveRepresentations.ProjectiveRep
open CurveImplementationProof

noncomputable section

local instance : DecidableEq CanonicalField.Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev RQuotient := CurveRepresentations.ProjectiveRep.SemanticQuotient
abbrev MPoint := P256Curve.W.toAffine.Point

/-- Execute the translated Rust scalar-multiplication entry point and extract
its raw output.  The identity fallback makes this definition total;
`GeneratedScalarMulSpec.run` proves that neither failure branch is reached on
a well-formed input. -/
def generatedScalarRaw (p : RPoint) (scalar : ScalarBytes) :
    group.ProjectivePoint :=
  match group.verification_mul_scalar_vartime p.1 scalar with
  | .ok out => out
  | .fail _ => ProjectiveRep.identity.1
  | .div => ProjectiveRep.identity.1

/-- The operational theorem needed to lift translated scalar multiplication.

All fields refer to the fixed evaluator-derived `generatedScalarRaw`.  The
semantic field uses `scalarNat`, because the Rust routine accepts arbitrary
unreduced bytes rather than a scalar-field value. -/
structure GeneratedScalarMulSpec : Prop where
  run : ∀ (p : RPoint) (scalar : ScalarBytes),
    group.verification_mul_scalar_vartime p.1 scalar =
      ok (generatedScalarRaw p scalar)
  wellFormed : ∀ (p : RPoint) (scalar : ScalarBytes),
    ProjectiveWellFormed (generatedScalarRaw p scalar)
  semantics : ∀ (p : RPoint) (scalar : ScalarBytes),
    (show RPoint from
      ⟨generatedScalarRaw p scalar, wellFormed p scalar⟩).toAffine =
        scalarNat scalar • p.toAffine

namespace GeneratedScalarMulSpec

/-- The representative returned by the translated Rust evaluator. -/
def repMul (h : GeneratedScalarMulSpec) (p : RPoint)
    (scalar : ScalarBytes) : RPoint :=
  ⟨generatedScalarRaw p scalar, h.wellFormed p scalar⟩

theorem repMul_raw (h : GeneratedScalarMulSpec) (p : RPoint)
    (scalar : ScalarBytes) :
    (h.repMul p scalar).1 = generatedScalarRaw p scalar :=
  rfl

theorem repMul_run (h : GeneratedScalarMulSpec) (p : RPoint)
    (scalar : ScalarBytes) :
    group.verification_mul_scalar_vartime p.1 scalar =
      ok (h.repMul p scalar).1 :=
  h.run p scalar

theorem repMul_semantics (h : GeneratedScalarMulSpec) (p : RPoint)
    (scalar : ScalarBytes) :
    (h.repMul p scalar).toAffine = scalarNat scalar • p.toAffine :=
  h.semantics p scalar

/-- Scalar multiplication on semantic quotient classes obtained by executing
the translated Rust evaluator on a representative. -/
def quotientMul (h : GeneratedScalarMulSpec) (scalar : ScalarBytes)
    (q : RQuotient) : RQuotient :=
  Quotient.liftOn q
    (fun p => Quotient.mk semanticSetoid (h.repMul p scalar))
    (by
      intro p p' hp
      apply Quotient.sound
      show (h.repMul p scalar).toAffine = (h.repMul p' scalar).toAffine
      rw [h.repMul_semantics, h.repMul_semantics, hp])

theorem quotientMul_mk (h : GeneratedScalarMulSpec) (scalar : ScalarBytes)
    (p : RPoint) :
    h.quotientMul scalar (Quotient.mk semanticSetoid p) =
      Quotient.mk semanticSetoid (h.repMul p scalar) :=
  rfl

/-- The quotient operation has the exact natural-number semantics of the byte
sequence consumed by Rust. -/
theorem quotientToAffine_mul (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) (q : RQuotient) :
    quotientToAffine (h.quotientMul scalar q) =
      scalarNat scalar • quotientToAffine q := by
  refine Quotient.inductionOn q ?_
  intro p
  exact h.repMul_semantics p scalar

/-- Under the already-proved operational additive group structure, translated
scalar multiplication is exactly repeated translated addition. -/
theorem quotientMul_eq_nsmul (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) (q : RQuotient) :
    h.quotientMul scalar q = scalarNat scalar • q := by
  apply generatedAddSpec.addEquivAffine.injective
  rw [map_nsmul]
  exact h.quotientToAffine_mul scalar q

/-! ## Unconditional natural-scalar laws -/

/-- Linearity in the point argument. -/
theorem quotientMul_add (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) (p q : RQuotient) :
    h.quotientMul scalar (p + q) =
      h.quotientMul scalar p + h.quotientMul scalar q := by
  simp only [h.quotientMul_eq_nsmul, nsmul_add]

/-- Additivity in byte scalars whenever `sum` encodes the exact natural sum.
This premise deliberately excludes 256-bit wraparound. -/
theorem quotientMul_add_of_scalarNat_eq (h : GeneratedScalarMulSpec)
    (a b sum : ScalarBytes)
    (hsum : scalarNat sum = scalarNat a + scalarNat b)
    (p : RQuotient) :
    h.quotientMul sum p = h.quotientMul a p + h.quotientMul b p := by
  rw [h.quotientMul_eq_nsmul, h.quotientMul_eq_nsmul,
    h.quotientMul_eq_nsmul, hsum, add_nsmul]

/-- Composition of translated scalar multiplications whenever `product`
encodes the exact natural product. -/
theorem quotientMul_comp_of_scalarNat_eq (h : GeneratedScalarMulSpec)
    (a b product : ScalarBytes)
    (hproduct : scalarNat product = scalarNat a * scalarNat b)
    (p : RQuotient) :
    h.quotientMul product p = h.quotientMul a (h.quotientMul b p) := by
  rw [h.quotientMul_eq_nsmul, h.quotientMul_eq_nsmul,
    h.quotientMul_eq_nsmul, hproduct]
  simpa [Nat.mul_comm] using (mul_nsmul p (scalarNat b) (scalarNat a))

theorem quotientMul_zero_of_scalarNat_eq_zero (h : GeneratedScalarMulSpec)
    (zero : ScalarBytes) (hzero : scalarNat zero = 0)
    (p : RQuotient) :
    h.quotientMul zero p = 0 := by
  simp [h.quotientMul_eq_nsmul, hzero]

theorem quotientMul_one_of_scalarNat_eq_one (h : GeneratedScalarMulSpec)
    (one : ScalarBytes) (hone : scalarNat one = 1)
    (p : RQuotient) :
    h.quotientMul one p = p := by
  simp [h.quotientMul_eq_nsmul, hone]

theorem quotientMul_point_zero (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) :
    h.quotientMul scalar 0 = 0 := by
  simp [h.quotientMul_eq_nsmul]

/-- For each fixed byte string, the evaluator-induced operation is an
additive endomorphism of the operational point group. -/
def quotientMulAddHom (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) : RQuotient →+ RQuotient where
  toFun := h.quotientMul scalar
  map_zero' := h.quotientMul_point_zero scalar
  map_add' := h.quotientMul_add scalar

@[simp]
theorem quotientMulAddHom_apply (h : GeneratedScalarMulSpec)
    (scalar : ScalarBytes) (p : RQuotient) :
    h.quotientMulAddHom scalar p = h.quotientMul scalar p :=
  rfl

/-! ## Conditional modular-scalar laws

An additive group carries the canonical `ZMod N`-module structure precisely
when multiplication by `N` vanishes.  We expose that hypothesis rather than
silently identifying `N` with the P-256 group order.
-/

/-- The canonical `ZMod N` module structure supplied by an explicit exponent
bound.  This is a named, reducible definition and is not installed globally. -/
@[reducible] def zmodModule (N : Nat)
    (hN : ∀ p : RQuotient, N • p = 0) : Module (ZMod N) RQuotient :=
  AddCommGroup.zmodModule hN

/-- With the annihilation hypothesis installed, the result returned by Rust
is scalar multiplication by the corresponding element of `ZMod N`. -/
theorem quotientMul_eq_zmod_smul (h : GeneratedScalarMulSpec)
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (scalar : ScalarBytes) (p : RQuotient) :
    letI : Module (ZMod N) RQuotient := zmodModule N hN
    h.quotientMul scalar p = (scalarNat scalar : ZMod N) • p := by
  letI : Module (ZMod N) RQuotient := zmodModule N hN
  rw [h.quotientMul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- Modular scalar additivity needs only equality modulo `N`, once the
annihilation hypothesis is supplied. -/
theorem quotientMul_add_of_zmod_eq (h : GeneratedScalarMulSpec)
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (a b sum : ScalarBytes)
    (hsum : (scalarNat sum : ZMod N) =
      (scalarNat a : ZMod N) + (scalarNat b : ZMod N))
    (p : RQuotient) :
    h.quotientMul sum p = h.quotientMul a p + h.quotientMul b p := by
  letI : Module (ZMod N) RQuotient := zmodModule N hN
  rw [h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN, hsum, add_smul]

/-- Modular composition needs only equality modulo `N`. -/
theorem quotientMul_comp_of_zmod_eq (h : GeneratedScalarMulSpec)
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (a b product : ScalarBytes)
    (hproduct : (scalarNat product : ZMod N) =
      (scalarNat a : ZMod N) * (scalarNat b : ZMod N))
    (p : RQuotient) :
    h.quotientMul product p = h.quotientMul a (h.quotientMul b p) := by
  letI : Module (ZMod N) RQuotient := zmodModule N hN
  rw [h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN, hproduct, mul_smul]

/-- Point-linearity remains unconditional, but this formulation records it as
one of the two module bilinearity laws at the modular boundary. -/
theorem quotientMul_add_zmod (h : GeneratedScalarMulSpec)
    (N : Nat) (hN : ∀ p : RQuotient, N • p = 0)
    (scalar : ScalarBytes) (p q : RQuotient) :
    h.quotientMul scalar (p + q) =
      h.quotientMul scalar p + h.quotientMul scalar q := by
  letI : Module (ZMod N) RQuotient := zmodModule N hN
  rw [h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN,
    h.quotientMul_eq_zmod_smul N hN, smul_add]

#print axioms repMul_run
#print axioms quotientMul_mk
#print axioms quotientToAffine_mul
#print axioms quotientMul_eq_nsmul
#print axioms quotientMul_add
#print axioms quotientMul_add_of_scalarNat_eq
#print axioms quotientMul_comp_of_scalarNat_eq
#print axioms quotientMul_zero_of_scalarNat_eq_zero
#print axioms quotientMul_one_of_scalarNat_eq_one
#print axioms quotientMulAddHom
#print axioms quotientMul_eq_zmod_smul
#print axioms quotientMul_add_of_zmod_eq
#print axioms quotientMul_comp_of_zmod_eq
#print axioms quotientMul_add_zmod

end GeneratedScalarMulSpec

end

end Secp256r1.ScalarOperationalQuotient
