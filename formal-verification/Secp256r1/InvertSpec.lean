import Secp256r1.VerificationApi.Funs
import Secp256r1.CanonicalField
import Secp256r1.OperationalSpec

/-!
The exact inversion proof boundary for the unrolled Aeneas extraction.

`CanonicalField.Rep` already has the private Rust representation invariant and
its field structure.  Thus an implementation theorem must name
`verification_invert` and show that its returned raw representative is the
Mathlib inverse.  Merely decoding the raw carrier is not enough.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.InvertRepObligation

open FieldQuotient CanonicalField

noncomputable section

abbrev Limbs := Array Std.U64 4#usize

def limbsNat (a : Limbs) : Nat :=
  FieldQuotient.rawNat ({ limbs := a } : RawFieldElement)

/-!
This is the one genuinely algorithmic obligation left by inversion.  It names
the Aeneas-generated binary extended-GCD function exactly.  A proof uses:

* termination measures `limbsNat u`, `limbsNat v` for the two halving loops;
* termination measure `limbsNat u + limbsNat v` for the outer loop;
* positivity and `Nat.Coprime (limbsNat u) (limbsNat v)`;
* the congruences `u = value*x1 (mod P)` and `v = value*x2 (mod P)`;
* bounds `x1,x2 < P`.

The translated `shr1_limbs` and `is_even_limbs` facts needed by those
invariants are proved separately in `InvertPrimitiveSpecs.lean`.
-/
def BinaryGcdObligation : Prop :=
  ∀ value : Limbs,
    0 < limbsNat value →
    limbsNat value < P →
    field.invert_canonical value ⦃ out =>
      limbsNat out < P ∧
      ((limbsNat out : F) = (limbsNat value : F)⁻¹) ⦄

/-- The exact externally visible nonzero inversion refinement statement. -/
def NonzeroInvertRefinement : Prop :=
  ∀ x : Rep, x ≠ 0 →
    ∃ (out : RawFieldElement) (_hout : IsCanonical out),
      field.verification_invert x.1 = ok (some out) ∧
      decodeRaw out = (decodeRep x)⁻¹

/-- The non-loop Montgomery boundary facts used to lift the binary-GCD result
back to the public Rust method.  These are shared with multiplication proofs;
they are kept separate so `BinaryGcdObligation` is visibly the only
inversion-specific arithmetic assumption. -/
structure MontgomeryBoundarySpecs : Prop where
  is_zero_false : ∀ x : Rep, x ≠ 0 →
    field.FieldElement.is_zero x.1 = ok false
  from_montgomery : ∀ x : Rep, x ≠ 0 →
    ∃ standard : Limbs,
      field.from_montgomery x.1.limbs = ok standard ∧
      0 < limbsNat standard ∧
      limbsNat standard < P ∧
      (limbsNat standard : F) = decodeRep x
  to_montgomery : ∀ standard : Limbs, limbsNat standard < P →
    ∃ out : Limbs,
      field.montgomery_mul standard field.R2 = ok out ∧
      IsCanonical ({ limbs := out } : RawFieldElement) ∧
      decodeRaw ({ limbs := out } : RawFieldElement) = (limbsNat standard : F)

theorem binary_gcd_and_boundary_imply_refinement
    (hgcd : BinaryGcdObligation) (hb : MontgomeryBoundarySpecs) :
    NonzeroInvertRefinement := by
  intro x hx
  obtain ⟨standard, hfrom, hpositive, hcanonical, hstandard⟩ :=
    hb.from_montgomery x hx
  obtain ⟨inverse, hinverse, hinverseCanonical, hinverseValue⟩ :=
    WP.spec_imp_exists (hgcd standard hpositive hcanonical)
  obtain ⟨out, hmount, houtCanonical, houtValue⟩ :=
    hb.to_montgomery inverse hinverseCanonical
  refine ⟨{ limbs := out }, houtCanonical, ?_, ?_⟩
  · simp [field.verification_invert, field.FieldElement.invert,
      hb.is_zero_false x hx, hfrom, hinverse, hmount]
  · rw [houtValue, hinverseValue, hstandard]

theorem nonzero_invert_is_mathlib_inv
    (h : NonzeroInvertRefinement) (x : Rep) (hx : x ≠ 0) :
    ∃ y : Rep,
      field.verification_invert x.1 = ok (some y.1) ∧ y = x⁻¹ := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h x hx
  exact ⟨⟨out, hout⟩, hrun, eq_inv_of_decode x out hout hdecode⟩

def zeroRep : Rep :=
  ⟨field.FieldElement.ZERO, by
    rw [IsCanonical, FieldQuotient.rawNat_ZERO]
    norm_num [P]⟩

theorem zeroRep_eq_zero : zeroRep = 0 := by
  apply decodeRep_injective
  rw [decodeRep_zero]
  exact FieldQuotient.decodeRaw_ZERO

theorem verification_invert_zero :
    field.verification_invert (0 : Rep).1 = ok none := by
  rw [← zeroRep_eq_zero]
  simp [field.verification_invert, field.FieldElement.invert,
    field.FieldElement.is_zero,
    field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq,
    field.FieldElement.ZERO, zeroRep,
    core.array.equality.PartialEqArray.eq,
    core.cmp.impls.PartialEqU64.ne, Array.repeat,
    List.allM]

/-- `Option` is part of the Rust contract: unlike Mathlib's total inverse,
Rust returns `none` at zero.  The nonzero branch returns the exact canonical
representative of the Mathlib inverse. -/
structure InvertRefinesField : Prop where
  nonzero : NonzeroInvertRefinement

local instance : DecidableEq Rep := Classical.decEq _

theorem verification_invert_exact (h : InvertRefinesField) (x : Rep) :
    field.verification_invert x.1 =
      if x = 0 then ok none else ok (some ((x⁻¹ : Rep).1)) := by
  split
  · subst x
    exact verification_invert_zero
  · obtain ⟨y, hy, hyeq⟩ := nonzero_invert_is_mathlib_inv h.nonzero x ‹x ≠ 0›
    simpa [hyeq] using hy

#print axioms nonzero_invert_is_mathlib_inv
#print axioms binary_gcd_and_boundary_imply_refinement
#print axioms verification_invert_exact

end
end Secp256r1.InvertRepObligation
