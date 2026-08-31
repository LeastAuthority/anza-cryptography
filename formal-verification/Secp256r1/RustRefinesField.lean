import Secp256r1.VerificationApi.Funs
import Secp256r1.CanonicalField
import Secp256r1.OperationalSpec

/-!
Exact end target for saying that `field.rs`, rather than merely its carrier,
implements the Mathlib field on canonical Montgomery representatives.

There are no axiom declarations here. `DecoderObligations` is a bundle of
theorems still to prove about the generated functions; `of_decoder_obligations`
shows that those theorems imply the exact operation equations.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.RustRefinesFieldTarget

open FieldQuotient CanonicalField

noncomputable section

/-- Every Mathlib operation is represented by the corresponding translated
Rust entry point. Rust inversion's `Option` contract is stated explicitly. -/
structure RustRefinesField : Prop where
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
  invert_zero : field.verification_invert (0 : Rep).1 = ok none
  invert_nonzero : ∀ x : Rep, x ≠ 0 →
    field.verification_invert x.1 = ok (some ((x⁻¹).1))

def zeroRep : Rep :=
  ⟨field.FieldElement.ZERO, by
    rw [IsCanonical, FieldQuotient.rawNat_ZERO]
    norm_num [P]⟩

def oneRep : Rep :=
  ⟨field.FieldElement.ONE, by
    rw [IsCanonical, FieldQuotient.rawNat_ONE]
    norm_num [RNat, P]⟩

theorem zeroRep_eq_zero : zeroRep = 0 := by
  apply decodeRep_injective
  rw [decodeRep_zero]
  exact FieldQuotient.decodeRaw_ZERO

theorem oneRep_eq_one : oneRep = 1 := by
  apply decodeRep_injective
  rw [decodeRep_one]
  exact FieldQuotient.decodeRaw_ONE

/-- Proven now: translated `ZERO` is exactly Mathlib zero on `Rep`. -/
theorem verification_zero_exact :
    field.verification_zero = ok ((0 : Rep).1) := by
  rw [← zeroRep_eq_zero]
  rfl

/-- Proven now: translated `ONE` is exactly Mathlib one on `Rep`. -/
theorem verification_one_exact :
    field.verification_one = ok ((1 : Rep).1) := by
  rw [← oneRep_eq_one]
  rfl

/-- Proven now: Rust's zero inversion branch returns `none`. -/
theorem verification_invert_zero_exact :
    field.verification_invert (0 : Rep).1 = ok none := by
  rw [← zeroRep_eq_zero]
  simp [field.verification_invert, field.FieldElement.invert,
    field.FieldElement.is_zero,
    field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq,
    field.FieldElement.ZERO, zeroRep,
    core.array.equality.PartialEqArray.eq,
    core.cmp.impls.PartialEqU64.ne, Array.repeat, List.allM]

/-- Arithmetic proof obligations in the most reusable form: canonical closure
plus a decoder equation. The shared `CanonicalField.eq_*_of_decode` lemmas turn
each field into an exact representative equality. -/
structure DecoderObligations : Prop where
  add : ∀ x y : Rep,
    ∃ out : RawFieldElement,
      IsCanonical out ∧
      field.verification_add x.1 y.1 = ok out ∧
      decodeRaw out = decodeRep x + decodeRep y
  sub : ∀ x y : Rep,
    ∃ out : RawFieldElement,
      IsCanonical out ∧
      field.verification_sub x.1 y.1 = ok out ∧
      decodeRaw out = decodeRep x - decodeRep y
  mul : ∀ x y : Rep,
    ∃ out : RawFieldElement,
      IsCanonical out ∧
      field.verification_mul x.1 y.1 = ok out ∧
      decodeRaw out = decodeRep x * decodeRep y
  neg : ∀ x : Rep,
    ∃ out : RawFieldElement,
      IsCanonical out ∧
      field.verification_neg x.1 = ok out ∧
      decodeRaw out = -decodeRep x
  invert_nonzero : ∀ x : Rep, x ≠ 0 →
    ∃ out : RawFieldElement,
      IsCanonical out ∧
      field.verification_invert x.1 = ok (some out) ∧
      decodeRaw out = (decodeRep x)⁻¹

theorem add_exact_of_decoder (h : DecoderObligations) (x y : Rep) :
    field.verification_add x.1 y.1 = ok ((x + y).1) := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h.add x y
  have heq : out = (x + y).1 :=
    congrArg Subtype.val (eq_add_of_decode x y out hout hdecode)
  rw [heq] at hrun
  exact hrun

theorem sub_exact_of_decoder (h : DecoderObligations) (x y : Rep) :
    field.verification_sub x.1 y.1 = ok ((x - y).1) := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h.sub x y
  have heq : out = (x - y).1 :=
    congrArg Subtype.val (eq_sub_of_decode x y out hout hdecode)
  rw [heq] at hrun
  exact hrun

theorem mul_exact_of_decoder (h : DecoderObligations) (x y : Rep) :
    field.verification_mul x.1 y.1 = ok ((x * y).1) := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h.mul x y
  have heq : out = (x * y).1 :=
    congrArg Subtype.val (eq_mul_of_decode x y out hout hdecode)
  rw [heq] at hrun
  exact hrun

theorem neg_exact_of_decoder (h : DecoderObligations) (x : Rep) :
    field.verification_neg x.1 = ok ((-x).1) := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h.neg x
  have heq : out = (-x).1 :=
    congrArg Subtype.val (eq_neg_of_decode x out hout hdecode)
  rw [heq] at hrun
  exact hrun

theorem invert_nonzero_exact_of_decoder
    (h : DecoderObligations) (x : Rep) (hx : x ≠ 0) :
    field.verification_invert x.1 = ok (some ((x⁻¹).1)) := by
  obtain ⟨out, hout, hrun, hdecode⟩ := h.invert_nonzero x hx
  have heq : out = (x⁻¹).1 :=
    congrArg Subtype.val (eq_inv_of_decode x out hout hdecode)
  rw [heq] at hrun
  exact hrun

/-- Completing the decoder obligations completes the implementation proof. -/
theorem of_decoder_obligations (h : DecoderObligations) : RustRefinesField where
  zero := verification_zero_exact
  one := verification_one_exact
  add := add_exact_of_decoder h
  sub := sub_exact_of_decoder h
  mul := mul_exact_of_decoder h
  neg := neg_exact_of_decoder h
  invert_zero := verification_invert_zero_exact
  invert_nonzero := invert_nonzero_exact_of_decoder h

#print axioms verification_zero_exact
#print axioms verification_one_exact
#print axioms verification_invert_zero_exact
#print axioms of_decoder_obligations

end
end Secp256r1.RustRefinesFieldTarget
