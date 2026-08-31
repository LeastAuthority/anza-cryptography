import Secp256r1.Primality
import Secp256r1.VerificationApi.Types
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.Setoid.Basic

/-!
# A finite-field quotient of the translated Rust representation

Aeneas exposes all four-limb values of `Secp256r1.field.FieldElement`, not the
private/canonical representation invariant of the Rust type.  We therefore
interpret every raw value as a 256-bit little-endian Montgomery residue and
identify values with equal decodings in `ZMod P`.

This file proves, without a representation axiom, that the resulting quotient
is equivalent to `ZMod P`.  It consequently carries Mathlib `Field`, `Fintype`,
and `Finite` instances and has exactly `P` elements.

This does not yet say that Aeneas-generated arithmetic agrees with the
transported quotient operations; those are separate refinement theorems.
-/

open Aeneas Aeneas.Std

namespace Secp256r1.FieldQuotient

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The secp256r1 base-field modulus. -/
abbrev P : ℕ :=
  115792089210356248762697446949407573530086143415290314195533631308867097853951

abbrev F := ZMod P
abbrev RawFieldElement := Secp256r1.field.FieldElement

/-- `2^256 mod P`, the Montgomery radix represented as a natural below `P`. -/
abbrev RNat : ℕ :=
  26959946660873538059280334323183841250350249843923952699046031785985

/-- The Montgomery radix inside the mathematical field. -/
abbrev R : F := (RNat : F)

theorem rNat_eq_two_pow_mod : RNat = 2 ^ 256 % P := by
  norm_num [RNat, P]

theorem R_eq_radix : R = (2 : F) ^ 256 := by
  change (RNat : F) = (2 : F) ^ 256
  calc
    (RNat : F) = ((2 ^ 256 % P : ℕ) : F) :=
      congrArg (fun n : ℕ ↦ (n : F)) rNat_eq_two_pow_mod
    _ = ((2 ^ 256 : ℕ) : F) := ZMod.natCast_mod _ _
    _ = (2 : F) ^ 256 := Nat.cast_pow 2 256

theorem R_ne_zero : R ≠ 0 := by
  change (RNat : F) ≠ 0
  intro h
  have hdvd : P ∣ RNat := (ZMod.natCast_eq_zero_iff RNat P).mp h
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num) hdvd

/-- Concatenate the four little-endian `u64` limbs into one 256-bit word. -/
def rawBits (x : RawFieldElement) : BitVec 256 :=
  (((x.limbs.val[3].bv ++ x.limbs.val[2].bv) ++ x.limbs.val[1].bv) ++
    x.limbs.val[0].bv)

/-- Split a 256-bit word into the exact Aeneas-generated four-limb type. -/
def ofRawBits (b : BitVec 256) : RawFieldElement :=
  { limbs :=
      Array.make 4#usize [
        ⟨b.extractLsb' 0 64⟩,
        ⟨b.extractLsb' 64 64⟩,
        ⟨b.extractLsb' 128 64⟩,
        ⟨b.extractLsb' 192 64⟩ ] }

theorem rawBits_ofRawBits (b : BitVec 256) : rawBits (ofRawBits b) = b := by
  simp only [rawBits, ofRawBits, Array.make, List.getElem_cons_zero,
    List.getElem_cons_succ]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := b) (start₂ := 192) (start₁ := 128) (len₁ := 64) (len₂ := 64)
      (by norm_num)]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := b) (start₂ := 128) (start₁ := 64) (len₁ := 64) (len₂ := 128)
      (by norm_num)]
  exact @BitVec.extractLsb'_append_extractLsb' 192 64 b

/-- The unsigned integer represented by all four little-endian limbs. -/
def rawNat (x : RawFieldElement) : ℕ := (rawBits x).toNat

@[simp]
theorem rawNat_ofRawBits (b : BitVec 256) :
    rawNat (ofRawBits b) = b.toNat := by
  simp only [rawNat, rawBits_ofRawBits]

/-- Decode a Montgomery representation into Mathlib's prime field. -/
def decodeRaw (x : RawFieldElement) : F :=
  (rawNat x : F) * R⁻¹

/-- Two raw Aeneas values are equivalent precisely when they denote the same
field element. -/
def rawSetoid : Setoid RawFieldElement := Setoid.ker decodeRaw

/-- The exact Aeneas-generated carrier, quotiented by Montgomery semantics. -/
abbrev Q := _root_.Quotient rawSetoid

/-- Decode a quotient class. -/
def decode : Q → F :=
  Quotient.lift decodeRaw (fun _ _ h => h)

/-- A concrete four-limb Montgomery encoding of a mathematical field value. -/
def encodeRaw (z : F) : RawFieldElement :=
  ofRawBits (BitVec.ofNat 256 (z * R).val)

@[simp]
theorem rawNat_encodeRaw (z : F) : rawNat (encodeRaw z) = (z * R).val := by
  rw [encodeRaw, rawNat_ofRawBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_trans (ZMod.val_lt _) (by norm_num : P < 2 ^ 256)

@[simp]
theorem decodeRaw_encodeRaw (z : F) : decodeRaw (encodeRaw z) = z := by
  rw [decodeRaw, rawNat_encodeRaw, ZMod.natCast_zmod_val, mul_assoc,
    mul_inv_cancel₀ R_ne_zero, mul_one]

theorem decodeRaw_surjective : Function.Surjective decodeRaw := fun z =>
  ⟨encodeRaw z, decodeRaw_encodeRaw z⟩

/-- Encode into a quotient class. -/
def encode (z : F) : Q := Quotient.mk rawSetoid (encodeRaw z)

@[simp]
theorem decode_encode (z : F) : decode (encode z) = z :=
  decodeRaw_encodeRaw z

@[simp]
theorem encode_decode (q : Q) : encode (decode q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Quotient.sound
  exact decodeRaw_encodeRaw (decodeRaw x)

/-- The semantic quotient is exactly Mathlib's prime field. -/
def equivZMod : Q ≃ F where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

/-- Transport Mathlib's field operations through `equivZMod`. -/
noncomputable instance instField : Field Q := equivZMod.field

noncomputable instance instFintype : Fintype Q :=
  Fintype.ofEquiv F equivZMod.symm

instance instFinite : Finite Q :=
  Finite.of_equiv F equivZMod.symm

theorem card_eq_modulus : Fintype.card Q = P := by
  rw [Fintype.card_congr equivZMod, ZMod.card]

theorem is_mathlib_finite_field :
    Nonempty (Field Q) ∧ Nonempty (Fintype Q) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-! ## Axiom audit -/

#print axioms rNat_eq_two_pow_mod
#print axioms R_eq_radix
#print axioms rawBits_ofRawBits
#print axioms decodeRaw_surjective
#print axioms equivZMod
#print axioms instField
#print axioms instFintype
#print axioms instFinite
#print axioms card_eq_modulus
#print axioms is_mathlib_finite_field

end Secp256r1.FieldQuotient
