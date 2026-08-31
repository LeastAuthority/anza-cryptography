import Secp256r1.VerificationApi.Funs
import Secp256r1.FieldQuotient

/-!
# First refinement lemmas for the generated API

These lemmas connect the two translated constants and their extraction-root
wrappers to the concrete Montgomery decoder.  Arithmetic refinement for
`verification_add`, `verification_sub`, `verification_mul`, and
`verification_neg` remains future work.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.FieldQuotient

theorem rawNat_ZERO :
    rawNat Secp256r1.field.FieldElement.ZERO = 0 := by
  norm_num [rawNat, rawBits, Secp256r1.field.FieldElement.ZERO,
    Array.repeat, Array.make]
  exact BitVec.toNat_zero

theorem decodeRaw_ZERO :
    decodeRaw Secp256r1.field.FieldElement.ZERO = 0 := by
  rw [decodeRaw, rawNat_ZERO]
  exact zero_mul _

theorem rawNat_ONE :
    rawNat Secp256r1.field.FieldElement.ONE = RNat := by
  norm_num [rawNat, rawBits, Secp256r1.field.FieldElement.ONE,
    Array.make, RNat]
  decide

theorem decodeRaw_ONE :
    decodeRaw Secp256r1.field.FieldElement.ONE = 1 := by
  rw [decodeRaw, rawNat_ONE]
  exact mul_inv_cancel₀ R_ne_zero

theorem verification_zero_returns_decoded_zero :
    ∃ x, Secp256r1.field.verification_zero = ok x ∧ decodeRaw x = 0 := by
  exact ⟨Secp256r1.field.FieldElement.ZERO, rfl, decodeRaw_ZERO⟩

theorem verification_one_returns_decoded_one :
    ∃ x, Secp256r1.field.verification_one = ok x ∧ decodeRaw x = 1 := by
  exact ⟨Secp256r1.field.FieldElement.ONE, rfl, decodeRaw_ONE⟩

/-! ## Axiom audit -/

#print axioms rawNat_ZERO
#print axioms decodeRaw_ZERO
#print axioms rawNat_ONE
#print axioms decodeRaw_ONE
#print axioms verification_zero_returns_decoded_zero
#print axioms verification_one_returns_decoded_one

end Secp256r1.FieldQuotient
