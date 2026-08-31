import Secp256r1.FieldQuotient

/-!
# Canonical Montgomery representatives

This is the carrier on which the translated Rust operations can implement the
field operations.  Unlike the unrestricted raw quotient, every element has a
unique representative below the modulus.
-/

open Aeneas Aeneas.Std

namespace Secp256r1.CanonicalField

open FieldQuotient

/-- The private Rust invariant made explicit in Lean. -/
def IsCanonical (x : RawFieldElement) : Prop := rawNat x < P

abbrev Rep := {x : RawFieldElement // IsCanonical x}

private theorem extract_concat_0 (a3 a2 a1 a0 : BitVec 64) :
    (((a3 ++ a2) ++ a1) ++ a0).extractLsb' 0 64 = a0 := by
  bv_decide

private theorem extract_concat_1 (a3 a2 a1 a0 : BitVec 64) :
    (((a3 ++ a2) ++ a1) ++ a0).extractLsb' 64 64 = a1 := by
  bv_decide

private theorem extract_concat_2 (a3 a2 a1 a0 : BitVec 64) :
    (((a3 ++ a2) ++ a1) ++ a0).extractLsb' 128 64 = a2 := by
  bv_decide

private theorem extract_concat_3 (a3 a2 a1 a0 : BitVec 64) :
    (((a3 ++ a2) ++ a1) ++ a0).extractLsb' 192 64 = a3 := by
  bv_decide

theorem ofRawBits_rawBits (x : RawFieldElement) :
    ofRawBits (rawBits x) = x := by
  rcases x with ⟨limbs⟩
  have hlimbs : (ofRawBits (rawBits ⟨limbs⟩)).limbs = limbs := by
    apply List.Vector.ext
    intro i
    fin_cases i <;>
      simp [ofRawBits, rawBits, Array.make, List.Vector.get,
        extract_concat_0, extract_concat_1, extract_concat_2, extract_concat_3]
  exact congrArg (fun l : Array Std.U64 4#usize =>
    ({ limbs := l } : RawFieldElement)) hlimbs

theorem rawBits_injective : Function.Injective rawBits :=
  Function.LeftInverse.injective ofRawBits_rawBits

theorem rawNat_injective : Function.Injective rawNat := by
  intro x y h
  apply rawBits_injective
  exact BitVec.toNat_injective h

/-- Decode a canonical Rust representation. -/
def decodeRep (x : Rep) : F := decodeRaw x.1

/-- Encode a mathematical value as its canonical Montgomery representative. -/
def encodeRep (z : F) : Rep :=
  ⟨encodeRaw z, by
    rw [IsCanonical, rawNat_encodeRaw]
    exact ZMod.val_lt _⟩

@[simp]
theorem decodeRep_encodeRep (z : F) : decodeRep (encodeRep z) = z :=
  decodeRaw_encodeRaw z

theorem rawNat_decode_roundtrip (x : Rep) :
    rawNat (encodeRaw (decodeRep x)) = rawNat x.1 := by
  rw [rawNat_encodeRaw, decodeRep, decodeRaw, mul_assoc,
    inv_mul_cancel₀ R_ne_zero, mul_one]
  exact ZMod.val_natCast_of_lt x.2

@[simp]
theorem encodeRep_decodeRep (x : Rep) : encodeRep (decodeRep x) = x := by
  apply Subtype.ext
  apply rawNat_injective
  exact rawNat_decode_roundtrip x

/-- Canonical Rust representatives are equivalent to the mathematical field. -/
def equivZMod : Rep ≃ F where
  toFun := decodeRep
  invFun := encodeRep
  left_inv := encodeRep_decodeRep
  right_inv := decodeRep_encodeRep

theorem decodeRep_injective : Function.Injective decodeRep :=
  equivZMod.injective

noncomputable instance instField : Field Rep := equivZMod.field
noncomputable instance instFintype : Fintype Rep :=
  Fintype.ofEquiv F equivZMod.symm
instance instFinite : Finite Rep := Finite.of_equiv F equivZMod.symm

@[simp] theorem decodeRep_zero : decodeRep (0 : Rep) = 0 :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_one : decodeRep (1 : Rep) = 1 :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_add (x y : Rep) :
    decodeRep (x + y) = decodeRep x + decodeRep y :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_sub (x y : Rep) :
    decodeRep (x - y) = decodeRep x - decodeRep y :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_mul (x y : Rep) :
    decodeRep (x * y) = decodeRep x * decodeRep y :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_neg (x : Rep) :
    decodeRep (-x) = -decodeRep x :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

@[simp] theorem decodeRep_inv (x : Rep) :
    decodeRep x⁻¹ = (decodeRep x)⁻¹ :=
  equivZMod.apply_eq_iff_eq_symm_apply.mpr rfl

theorem eq_add_of_decode (x y : Rep) (out : RawFieldElement)
    (hout : IsCanonical out)
    (hdecode : decodeRaw out = decodeRep x + decodeRep y) :
    (⟨out, hout⟩ : Rep) = x + y := by
  apply decodeRep_injective
  change decodeRaw out = decodeRep (x + y)
  rw [decodeRep_add]
  exact hdecode

theorem eq_sub_of_decode (x y : Rep) (out : RawFieldElement)
    (hout : IsCanonical out)
    (hdecode : decodeRaw out = decodeRep x - decodeRep y) :
    (⟨out, hout⟩ : Rep) = x - y := by
  apply decodeRep_injective
  change decodeRaw out = decodeRep (x - y)
  rw [decodeRep_sub]
  exact hdecode

theorem eq_mul_of_decode (x y : Rep) (out : RawFieldElement)
    (hout : IsCanonical out)
    (hdecode : decodeRaw out = decodeRep x * decodeRep y) :
    (⟨out, hout⟩ : Rep) = x * y := by
  apply decodeRep_injective
  change decodeRaw out = decodeRep (x * y)
  rw [decodeRep_mul]
  exact hdecode

theorem eq_neg_of_decode (x : Rep) (out : RawFieldElement)
    (hout : IsCanonical out)
    (hdecode : decodeRaw out = -decodeRep x) :
    (⟨out, hout⟩ : Rep) = -x := by
  apply decodeRep_injective
  change decodeRaw out = decodeRep (-x)
  rw [decodeRep_neg]
  exact hdecode

theorem eq_inv_of_decode (x : Rep) (out : RawFieldElement)
    (hout : IsCanonical out)
    (hdecode : decodeRaw out = (decodeRep x)⁻¹) :
    (⟨out, hout⟩ : Rep) = x⁻¹ := by
  apply decodeRep_injective
  change decodeRaw out = decodeRep x⁻¹
  rw [decodeRep_inv]
  exact hdecode

theorem card_eq_modulus : Fintype.card Rep = P := by
  rw [Fintype.card_congr equivZMod, ZMod.card]

theorem is_mathlib_finite_field :
    Nonempty (Field Rep) ∧ Nonempty (Fintype Rep) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

#print axioms equivZMod
#print axioms instField
#print axioms card_eq_modulus
#print axioms is_mathlib_finite_field

end Secp256r1.CanonicalField
