import Secp256r1.MulSpec
import Secp256r1.InvertSpec
import Secp256r1.AddSubNegSpec

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.InvertMontgomeryBoundary

open FieldQuotient CanonicalField InvertRepObligation MulRefinement

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Limbs := Array Std.U64 4#usize

theorem limbsNat_eq_limbs4 (a : Limbs) :
    InvertRepObligation.limbsNat a = MulRefinement.limbs4Nat a := by
  unfold InvertRepObligation.limbsNat
  rw [MulRefinement.rawNat_eq_limbs4]

theorem limbs4Nat_R2_lt : limbs4Nat field.R2 < P := by
  norm_num [limbs4Nat, field.R2, B, P, Array.make]

theorem cast_limbs4Nat_R2 :
    ((limbs4Nat field.R2 : Nat) : F) = R * R := by
  change ((limbs4Nat field.R2 : Nat) : ZMod P) =
    (RNat : ZMod P) * (RNat : ZMod P)
  rw [← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff' _ _ P).2
  norm_num [limbs4Nat, field.R2, B, RNat, P, Array.make]

theorem from_montgomery_spec (a : Limbs) (ha : limbs4Nat a < P) :
    field.from_montgomery a ⦃ out =>
      limbs4Nat out < P ∧
      ((limbs4Nat out : Nat) : F) =
        ((limbs4Nat a : Nat) : F) * R⁻¹ ⦄ := by
  unfold field.from_montgomery
  step*
  all_goals
    subst i
    subst i1
    subst i2
    subst i3
  · have hp : P < P * P := by norm_num [P]
    simpa [limbs8Nat, limbs4Nat, Array.make] using lt_trans ha hp
  · have hpad :
        limbs8Nat
          (Array.make 8#usize
            [a.val[0], a.val[1], a.val[2], a.val[3],
              0#u64, 0#u64, 0#u64, 0#u64]) = limbs4Nat a := by
        simp [limbs8Nat, limbs4Nat, Array.make]
    rw [hpad, cast_B4_eq_R] at out_post2
    constructor
    · exact out_post1
    · calc
        ((limbs4Nat out : Nat) : F) =
            (((limbs4Nat out : Nat) : F) * R) * R⁻¹ := by
              symm
              rw [mul_assoc, mul_inv_cancel₀ R_ne_zero, mul_one]
        _ = ((limbs4Nat a : Nat) : F) * R⁻¹ := by rw [out_post2]

theorem to_montgomery_spec (a : Limbs) (ha : limbs4Nat a < P) :
    field.montgomery_mul a field.R2 ⦃ out =>
      limbs4Nat out < P ∧
      decodeRaw ({ limbs := out } : RawFieldElement) =
        ((limbs4Nat a : Nat) : F) ⦄ := by
  apply WP.spec_mono (montgomery_mul_spec a field.R2 ha limbs4Nat_R2_lt)
  intro out hout
  rcases hout with ⟨houtCanonical, houtEq⟩
  constructor
  · exact houtCanonical
  · rw [cast_B4_eq_R, Nat.cast_mul, cast_limbs4Nat_R2] at houtEq
    unfold decodeRaw
    rw [MulRefinement.rawNat_eq_limbs4]
    have houtEq' :
        ((limbs4Nat out : Nat) : F) =
          ((limbs4Nat a : Nat) : F) * R := by
      apply mul_right_cancel₀ R_ne_zero
      simpa only [mul_assoc] using houtEq
    rw [houtEq', mul_assoc, mul_inv_cancel₀ R_ne_zero, mul_one]

theorem is_zero_false (x : Rep) (hx : x ≠ 0) :
    field.FieldElement.is_zero x.1 = ok false := by
  obtain ⟨flag, hrun, hflag⟩ :=
    WP.spec_imp_exists (UnrolledOpsProof.is_zero_spec x.1)
  cases flag with
  | false => exact hrun
  | true =>
      exfalso
      apply hx
      apply decodeRep_injective
      rw [decodeRep_zero]
      change decodeRaw x.1 = 0
      unfold decodeRaw
      rw [hflag.mp rfl, Nat.cast_zero, zero_mul]

theorem montgomery_boundary_specs : MontgomeryBoundarySpecs where
  is_zero_false := is_zero_false
  from_montgomery := by
    intro x hx
    have hxCanonical : limbs4Nat x.1.limbs < P := by
      rw [← MulRefinement.rawNat_eq_limbs4]
      exact x.2
    obtain ⟨standard, hrun, hcanonical, hvalue⟩ :=
      WP.spec_imp_exists (from_montgomery_spec x.1.limbs hxCanonical)
    have hdecode : ((limbs4Nat standard : Nat) : F) = decodeRep x := by
      change ((limbs4Nat standard : Nat) : F) =
        ((rawNat x.1 : Nat) : F) * R⁻¹
      rw [MulRefinement.rawNat_eq_limbs4]
      exact hvalue
    have hpositive : 0 < InvertRepObligation.limbsNat standard := by
      rw [limbsNat_eq_limbs4]
      apply Nat.pos_of_ne_zero
      intro hzero
      apply hx
      apply decodeRep_injective
      rw [decodeRep_zero, ← hdecode, hzero, Nat.cast_zero]
    refine ⟨standard, hrun, hpositive, ?_, ?_⟩
    · rwa [limbsNat_eq_limbs4]
    · simpa [limbsNat_eq_limbs4] using hdecode
  to_montgomery := by
    intro standard hstandard
    have hstandard' : limbs4Nat standard < P := by
      rwa [← limbsNat_eq_limbs4]
    obtain ⟨out, hrun, houtCanonical, houtValue⟩ :=
      WP.spec_imp_exists (to_montgomery_spec standard hstandard')
    refine ⟨out, hrun, ?_, ?_⟩
    · rwa [IsCanonical, MulRefinement.rawNat_eq_limbs4]
    · simpa [limbsNat_eq_limbs4] using houtValue

#print axioms limbs4Nat_R2_lt
#print axioms cast_limbs4Nat_R2
#print axioms from_montgomery_spec
#print axioms to_montgomery_spec
#print axioms montgomery_boundary_specs

end Secp256r1.InvertMontgomeryBoundary
