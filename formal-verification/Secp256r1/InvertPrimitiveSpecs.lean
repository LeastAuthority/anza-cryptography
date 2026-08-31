import Secp256r1.VerificationApi.Funs
import Secp256r1.FieldQuotient

open Aeneas Aeneas.Std Result

namespace Secp256r1.InvertPrimitiveSpecs

open FieldQuotient

set_option maxRecDepth 8192

abbrev Limbs := Array Std.U64 4#usize

def asRaw (a : Limbs) : RawFieldElement := { limbs := a }
def limbsNat (a : Limbs) : Nat := rawNat (asRaw a)

def shr1WithCarryExpected (a : Limbs) (carry : Std.U64) : Limbs :=
  Array.make 4#usize [
    ⟨(a.val[0].bv >>> 1) ||| (a.val[1].bv <<< 63)⟩,
    ⟨(a.val[1].bv >>> 1) ||| (a.val[2].bv <<< 63)⟩,
    ⟨(a.val[2].bv >>> 1) ||| (a.val[3].bv <<< 63)⟩,
    ⟨(a.val[3].bv >>> 1) ||| (carry.bv <<< 63)⟩ ]

theorem shr1_limbs_with_carry_result (a : Limbs) (carry : Std.U64) :
    field.shr1_limbs_with_carry a carry
      ⦃ out => out = shr1WithCarryExpected a carry ⦄ := by
  unfold field.shr1_limbs_with_carry
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  step
  apply List.Vector.ext
  intro j
  fin_cases j <;>
    simp [shr1WithCarryExpected, Array.make, List.Vector.get] <;>
    apply U64.bv_eq_imp_eq <;>
    simp_all

theorem shr1_limbs_result (a : Limbs) :
    field.shr1_limbs a
      ⦃ out => out = shr1WithCarryExpected a 0#u64 ⦄ := by
  unfold field.shr1_limbs
  step with shr1_limbs_with_carry_result
  simpa using out_post

set_option linter.unnecessarySeqFocus false in
theorem rawBits_shr1_expected (a : Limbs) :
    rawBits (asRaw (shr1WithCarryExpected a 0#u64)) =
      rawBits (asRaw a) >>> 1 := by
  change
    (((((a.val[3].bv >>> 1) ||| (0#64 <<< 63)) ++
        ((a.val[2].bv >>> 1) ||| (a.val[3].bv <<< 63))) ++
        ((a.val[1].bv >>> 1) ||| (a.val[2].bv <<< 63))) ++
        ((a.val[0].bv >>> 1) ||| (a.val[1].bv <<< 63))) =
      (((a.val[3].bv ++ a.val[2].bv) ++ a.val[1].bv) ++ a.val[0].bv) >>> 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split_ifs <;> simp_all <;> try omega
  all_goals try simp (discharger := omega) [← BitVec.getLsbD_eq_getElem]
  all_goals try (congr 1 <;> omega)
  all_goals
    by_cases h₁ : i - 64 < 63
    · simp [h₁]
      congr 1 <;> omega
    · have h₂ : i - 64 - 64 < 63 := by omega
      simp [h₁, h₂]
      congr 1 <;> omega

theorem limbsNat_shr1_expected (a : Limbs) :
    limbsNat (shr1WithCarryExpected a 0#u64) = limbsNat a / 2 := by
  rw [limbsNat, limbsNat, rawNat, rawNat, rawBits_shr1_expected,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shr1_limbs_spec (a : Limbs) :
    field.shr1_limbs a ⦃ out => limbsNat out = limbsNat a / 2 ⦄ := by
  step with shr1_limbs_result
  simpa [out_post] using limbsNat_shr1_expected a

theorem limbsNat_testBit_zero (a : Limbs) :
    (limbsNat a).testBit 0 = a.val[0].val.testBit 0 := by
  change (rawBits (asRaw a)).toNat.testBit 0 = a.val[0].bv.toNat.testBit 0
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
  change
    ((((a.val[3].bv ++ a.val[2].bv) ++ a.val[1].bv) ++ a.val[0].bv)[0]) =
      a.val[0].bv[0]
  bv_decide

theorem limbsNat_even_iff_low_limb (a : Limbs) :
    Even (limbsNat a) ↔ Even a.val[0].val := by
  rw [Nat.even_iff, Nat.mod_two_eq_zero_iff_testBit_zero,
    limbsNat_testBit_zero, ← Nat.mod_two_eq_zero_iff_testBit_zero,
    ← Nat.even_iff]

theorem is_even_limbs_spec (a : Limbs) :
    field.is_even_limbs a ⦃ b => (b = true ↔ Even (limbsNat a)) ⦄ := by
  unfold field.is_even_limbs
  step
  step
  rw [limbsNat_even_iff_low_limb, Nat.even_iff]
  rw [decide_eq_true_iff, UScalar.eq_equiv]
  rw [i1_post1, i_post]
  change ((a.val[0].bv &&& 1#64).toNat = 0) ↔ a.val[0].bv.toNat % 2 = 0
  simp

end Secp256r1.InvertPrimitiveSpecs
