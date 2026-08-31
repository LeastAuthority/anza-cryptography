import Secp256r1.VerificationApi.Funs
import Secp256r1.CanonicalField

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.UnrolledOpsProof

open FieldQuotient

set_option maxRecDepth 8192

abbrev B : ℕ := 18446744073709551616
abbrev B4 : ℕ := 2 ^ 256

/-- Polynomial interpretation of a four-limb little-endian array. -/
def limbsNat (a : Array Std.U64 4#usize) : ℕ :=
  a.val[0].val + B * a.val[1].val + B ^ 2 * a.val[2].val +
    B ^ 3 * a.val[3].val

@[simp] theorem limbsNat_make4 (a0 a1 a2 a3 : Std.U64) :
    limbsNat (Array.make 4#usize [a0, a1, a2, a3]) =
      a0.val + B * a1.val + B ^ 2 * a2.val + B ^ 3 * a3.val := by
  simp [limbsNat, Array.make]

theorem BitVec.toNat_append_eq (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    Nat.shiftLeft_eq_mul_pow]

theorem rawNat_eq_limbsNat (x : RawFieldElement) :
    rawNat x = limbsNat x.limbs := by
  simp only [rawNat, rawBits, BitVec.toNat_append_eq, UScalar.val]
  simp only [limbsNat, B]
  simp only [U64.bv_toNat]
  ring

theorem limbsNat_lt (a : Array Std.U64 4#usize) : limbsNat a < B4 := by
  have h0 := a.val[0].bv.isLt
  have h1 := a.val[1].bv.isLt
  have h2 := a.val[2].bv.isLt
  have h3 := a.val[3].bv.isLt
  change a.val[0].val < 2^64 at h0
  change a.val[1].val < 2^64 at h1
  change a.val[2].val < 2^64 at h2
  change a.val[3].val < 2^64 at h3
  norm_num [limbsNat, B, B4] at h0 h1 h2 h3 ⊢
  omega

@[step] theorem add_limb_spec (a b carry : Std.U64) (hcarry : carry.val ≤ 1) :
    field.add_limb a b carry ⦃ sum carry' =>
      sum.val + carry'.val * B = a.val + b.val + carry.val ∧
      carry'.val ≤ 1 ⦄ := by
  unfold field.add_limb
  step*
  by_cases h : carry1 = true
  · simp only [h, ↓reduceIte, lift, core.convert.num.FromU64Bool.from]
    norm_num [B]
    scalar_tac +split
  · have hf : carry1 = false := Bool.eq_false_of_not_eq_true h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, lift,
      core.convert.num.FromU64Bool.from]
    norm_num [B]
    scalar_tac +split

@[step] theorem add_limbs_spec (a b : Array Std.U64 4#usize) :
    field.add_limbs a b ⦃ out carry =>
      limbsNat out + carry.val * B4 = limbsNat a + limbsNat b ∧
      carry.val ≤ 1 ⦄ := by
  unfold field.add_limbs
  step*
  rw [limbsNat_make4]
  simp only [limbsNat]
  simp_all only
  norm_num [B, B4] at *
  omega

@[step] theorem sub_limb_spec (a b borrow : Std.U64)
    (hborrow : borrow.val ≤ 1) :
    field.sub_limb a b borrow ⦃ difference borrow' =>
      difference.val + b.val + borrow.val = a.val + borrow'.val * B ∧
      borrow'.val ≤ 1 ⦄ := by
  unfold field.sub_limb
  step*
  by_cases h : borrow1 = true
  · simp only [h, ↓reduceIte, lift, core.convert.num.FromU64Bool.from]
    norm_num [B]
    scalar_tac +split
  · have hf : borrow1 = false := Bool.eq_false_of_not_eq_true h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, lift,
      core.convert.num.FromU64Bool.from]
    norm_num [B]
    scalar_tac +split

@[step] theorem sub_limbs_spec (a b : Array Std.U64 4#usize) :
    field.sub_limbs a b ⦃ out borrow =>
      limbsNat out + limbsNat b = limbsNat a + borrow.val * B4 ∧
      borrow.val ≤ 1 ⦄ := by
  unfold field.sub_limbs
  step*
  rw [limbsNat_make4]
  simp only [limbsNat]
  simp_all only
  norm_num [B, B4] at *
  omega

theorem limbsNat_modulus : limbsNat field.MODULUS = P := by
  unfold field.MODULUS
  norm_num [limbsNat, Array.make, B, P]

theorem rawNat_zero : rawNat field.FieldElement.ZERO = 0 := by
  rw [rawNat_eq_limbsNat]
  unfold field.FieldElement.ZERO
  norm_num [limbsNat, Array.repeat]

theorem fieldElement_eq_iff_limbs (x y : RawFieldElement) :
    x = y ↔ x.limbs = y.limbs := by
  cases x
  cases y
  simp only [field.FieldElement.mk.injEq]

@[step] theorem array_u64_eq_spec (a b : Array Std.U64 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b
      ⦃r => r ↔ a = b⦄ := by
  have hne : ∀ x y : Std.U64,
      core.cmp.PartialEqU64.ne x y ⦃r => r ↔ ¬ x = y⦄ := by
    intro x y
    simp [core.cmp.impls.PartialEqU64.ne, liftFun2]
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU64 a.to_slice b.to_slice hne
  have hab : a.to_slice = b.to_slice ↔ a = b := by
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun s : Slice Std.U64 => s.val) h
    · intro h
      subst b
      rfl
  apply WP.spec_mono (by
    simpa [core.array.equality.PartialEqArray.eq,
      core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using hs)
  intro r hr
  exact hr.trans hab

@[step] theorem is_zero_spec (self : RawFieldElement) :
    field.FieldElement.is_zero self ⦃r => r ↔ rawNat self = 0⦄ := by
  unfold field.FieldElement.is_zero
  unfold field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq
  apply WP.spec_mono (array_u64_eq_spec self.limbs field.FieldElement.ZERO.limbs)
  intro r hr
  rw [← fieldElement_eq_iff_limbs] at hr
  constructor
  · intro htrue
    have heq := hr.mp htrue
    rw [heq, rawNat_zero]
  · intro hzero
    apply hr.mpr
    apply CanonicalField.rawNat_injective
    rw [rawNat_zero]
    exact hzero

def reduceOnce (n : ℕ) : ℕ := if P ≤ n then n - P else n

theorem reduceOnce_eq_mod (n : ℕ) (hn : n < 2 * P) :
    reduceOnce n = n % P := by
  by_cases h : P ≤ n
  · simp only [reduceOnce, h, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]
    omega
  · have hlt : n < P := by omega
    simp [reduceOnce, h, Nat.mod_eq_of_lt hlt]

theorem reduceOnce_lt (n : ℕ) (hn : n < 2 * P) : reduceOnce n < P := by
  by_cases h : P ≤ n <;> simp only [reduceOnce, h, ↓reduceIte] <;> omega

@[step] theorem reduce_sum_spec (sum : Array Std.U64 4#usize) (carry : Std.U64)
    (hcarry : carry.val ≤ 1)
    (htotal : limbsNat sum + carry.val * B4 < 2 * P) :
    field.reduce_sum sum carry ⦃ out =>
      limbsNat out = reduceOnce (limbsNat sum + carry.val * B4) ∧
      limbsNat out < P ⦄ := by
  unfold field.reduce_sum
  step as ⟨reduced, borrow, hsub, hborrow⟩
  rw [limbsNat_modulus] at hsub
  split
  · simp_all
    have hred := limbsNat_lt reduced
    have hsum := limbsNat_lt sum
    norm_num [B4, P] at htotal hsub hred hsum hcarry hborrow
    have hc : carry.val = 1 := by omega
    have hsP : limbsNat sum < P := by
      norm_num [P]
      omega
    have hb : borrow.val = 1 := by
      have hcases : borrow.val = 0 ∨ borrow.val = 1 := by omega
      rcases hcases with hb0 | hb1
      · simp only [hb0, zero_mul, add_zero] at hsub
        omega
      · exact hb1
    unfold reduceOnce
    split_ifs with hif
    · norm_num [B4, P] at *
      constructor <;> omega
    · norm_num [B4, P] at *
      omega
  · split
    · simp_all
      have hred := limbsNat_lt reduced
      have hsum := limbsNat_lt sum
      norm_num [B4, P] at htotal hsub hred hsum
      unfold reduceOnce
      split_ifs with hif
      · norm_num [B4, P] at *
        constructor <;> omega
      · norm_num [B4, P] at *
        omega
    · simp_all
      have hred := limbsNat_lt reduced
      have hsum := limbsNat_lt sum
      norm_num [B4, P] at htotal hsub hred hsum hborrow
      have hb : borrow.val = 1 := by omega
      have hsP : limbsNat sum < P := by
        norm_num [P]
        omega
      unfold reduceOnce
      split_ifs with hif
      · exact (not_le_of_gt hsP hif).elim
      · exact ⟨rfl, hsP⟩

/-- The private Rust invariant, made explicit for operation specifications. -/
def Canonical (x : RawFieldElement) : Prop := rawNat x < P

theorem canonical_zero : Canonical field.FieldElement.ZERO := by
  rw [Canonical, rawNat_zero]
  norm_num [P]

theorem decodeRaw_zero : decodeRaw field.FieldElement.ZERO = 0 := by
  unfold decodeRaw
  rw [rawNat_zero]
  rw [Nat.cast_zero, zero_mul]

@[step] theorem verification_add_spec (a b : RawFieldElement)
    (ha : Canonical a) (hb : Canonical b) :
    field.verification_add a b ⦃ out =>
      Canonical out ∧ decodeRaw out = decodeRaw a + decodeRaw b ⦄ := by
  unfold field.verification_add
  unfold field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add
  step as ⟨sum, carry, hsum, hcarry⟩
  have htotalEq :
      limbsNat sum + carry.val * B4 = rawNat a + rawNat b := by
    simpa only [rawNat_eq_limbsNat] using hsum
  have htotal : limbsNat sum + carry.val * B4 < 2 * P := by
    rw [htotalEq]
    rw [Canonical] at ha hb
    omega
  step as ⟨out, hout, houtCanonical⟩
  constructor
  · rw [Canonical, rawNat_eq_limbsNat]
    exact houtCanonical
  · unfold decodeRaw
    rw [rawNat_eq_limbsNat, hout, reduceOnce_eq_mod _ htotal,
      ZMod.natCast_mod, htotalEq, Nat.cast_add]
    ring

@[step] theorem verification_sub_spec (a b : RawFieldElement)
    (ha : Canonical a) (hb : Canonical b) :
    field.verification_sub a b ⦃ out =>
      Canonical out ∧ decodeRaw out = decodeRaw a - decodeRaw b ⦄ := by
  have haN : limbsNat a.limbs < P := by
    simpa only [Canonical, rawNat_eq_limbsNat] using ha
  have hbN : limbsNat b.limbs < P := by
    simpa only [Canonical, rawNat_eq_limbsNat] using hb
  unfold field.verification_sub
  unfold field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub
  step as ⟨difference, borrow, hdiff, hborrow⟩
  step as ⟨corrected, carry, hcorrected, hcarry⟩
  rw [limbsNat_modulus] at hcorrected
  split
  · simp_all
    have hdiffBound := limbsNat_lt difference
    have hborrow0 : borrow.val = 0 := by scalar_tac
    constructor
    · rw [Canonical, rawNat_eq_limbsNat]
      change limbsNat difference < P
      omega
    · unfold decodeRaw
      simp only [rawNat_eq_limbsNat]
      have hcast := congrArg (fun n : ℕ => (n : F)) hdiff
      simp only [Nat.cast_add] at hcast
      have hraw : (limbsNat difference : F) =
          (limbsNat a.limbs : F) - (limbsNat b.limbs : F) := by
        linear_combination hcast
      rw [hraw]
      ring
  · simp_all
    have hdiffBound := limbsNat_lt difference
    have hcorrectedBound := limbsNat_lt corrected
    have hborrow1 : borrow.val = 1 := by omega
    simp only [hborrow1, one_mul] at hdiff
    have hab : limbsNat a.limbs < limbsNat b.limbs := by
      by_contra hn
      have : limbsNat b.limbs ≤ limbsNat a.limbs := by omega
      omega
    have hcarry1 : carry.val = 1 := by
      have hcases : carry.val = 0 ∨ carry.val = 1 := by omega
      rcases hcases with hc0 | hc1
      · simp only [hc0, zero_mul, add_zero] at hcorrected
        omega
      · exact hc1
    simp only [hcarry1, one_mul] at hcorrected
    have houtEq : limbsNat corrected + limbsNat b.limbs =
        limbsNat a.limbs + P := by omega
    constructor
    · rw [Canonical, rawNat_eq_limbsNat]
      change limbsNat corrected < P
      omega
    · unfold decodeRaw
      simp only [rawNat_eq_limbsNat]
      have hcast := congrArg (fun n : ℕ => (n : F)) houtEq
      simp only [Nat.cast_add] at hcast
      rw [ZMod.natCast_self, add_zero] at hcast
      have hraw : (limbsNat corrected : F) =
          (limbsNat a.limbs : F) - (limbsNat b.limbs : F) := by
        linear_combination hcast
      rw [hraw]
      ring

@[step] theorem verification_neg_spec (a : RawFieldElement)
    (ha : Canonical a) :
    field.verification_neg a ⦃ out =>
      Canonical out ∧ decodeRaw out = -decodeRaw a ⦄ := by
  unfold field.verification_neg
  unfold field.FieldElement.Insts.CoreOpsArithNegFieldElement.neg
  step as ⟨isZero, hzero⟩
  split
  · simp_all
    unfold decodeRaw
    rw [hzero, Nat.cast_zero, zero_mul, neg_zero]
  · simp_all
    change field.verification_sub field.FieldElement.ZERO a ⦃out =>
      Canonical out ∧ decodeRaw out = -decodeRaw a⦄
    apply WP.spec_mono
      (verification_sub_spec field.FieldElement.ZERO a canonical_zero ha)
    intro out hout
    rw [decodeRaw_zero, zero_sub] at hout
    exact hout

theorem verification_add_eq_rep (a b : CanonicalField.Rep) :
    field.verification_add a.1 b.1 = ok ((a + b).1) := by
  have ha : Canonical a.1 := a.2
  have hb : Canonical b.1 := b.2
  rcases WP.spec_imp_exists (verification_add_spec a.1 b.1 ha hb) with
    ⟨out, hrun, hcan, hdecode⟩
  have hcan' : CanonicalField.IsCanonical out := hcan
  have heq : (⟨out, hcan'⟩ : CanonicalField.Rep) = a + b :=
    CanonicalField.eq_add_of_decode a b out hcan' hdecode
  have hout : out = (a + b).1 := congrArg Subtype.val heq
  rw [hrun, hout]

theorem verification_sub_eq_rep (a b : CanonicalField.Rep) :
    field.verification_sub a.1 b.1 = ok ((a - b).1) := by
  have ha : Canonical a.1 := a.2
  have hb : Canonical b.1 := b.2
  rcases WP.spec_imp_exists (verification_sub_spec a.1 b.1 ha hb) with
    ⟨out, hrun, hcan, hdecode⟩
  have hcan' : CanonicalField.IsCanonical out := hcan
  have heq : (⟨out, hcan'⟩ : CanonicalField.Rep) = a - b :=
    CanonicalField.eq_sub_of_decode a b out hcan' hdecode
  have hout : out = (a - b).1 := congrArg Subtype.val heq
  rw [hrun, hout]

theorem verification_neg_eq_rep (a : CanonicalField.Rep) :
    field.verification_neg a.1 = ok ((-a).1) := by
  have ha : Canonical a.1 := a.2
  rcases WP.spec_imp_exists (verification_neg_spec a.1 ha) with
    ⟨out, hrun, hcan, hdecode⟩
  have hcan' : CanonicalField.IsCanonical out := hcan
  have heq : (⟨out, hcan'⟩ : CanonicalField.Rep) = -a :=
    CanonicalField.eq_neg_of_decode a out hcan' hdecode
  have hout : out = (-a).1 := congrArg Subtype.val heq
  rw [hrun, hout]

end Secp256r1.UnrolledOpsProof
