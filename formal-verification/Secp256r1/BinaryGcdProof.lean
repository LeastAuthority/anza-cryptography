import Secp256r1.AddSubNegSpec
import Secp256r1.InvertPrimitiveSpecs
import Secp256r1.InvertSpec

/-!
# Correctness and termination of the translated binary-GCD inversion

This file proves invariants and decreasing natural-number measures for both
inner loops and the outer loop, then discharges the exact inversion obligation
used by `InvertSpec`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.BinaryGcdProof

open FieldQuotient
open UnrolledOpsProof

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Limbs := Array Std.U64 4#usize

abbrev N (a : Limbs) : Nat := UnrolledOpsProof.limbsNat a

theorem rawNat_eq_N (a : Limbs) :
    FieldQuotient.rawNat ({ limbs := a } : RawFieldElement) = N a := by
  exact UnrolledOpsProof.rawNat_eq_limbsNat _

theorem N_lt (a : Limbs) : N a < B4 := UnrolledOpsProof.limbsNat_lt a

theorem N_modulus : N field.MODULUS = P := UnrolledOpsProof.limbsNat_modulus

private theorem high_bit_concat (hi0 hi1 l2 l1 l0 : BitVec 64)
    (hhi : hi1.toNat = hi0.toNat + 2^63)
    (hbase : ((((hi0 ++ l2) ++ l1) ++ l0).toNat < 2^255)) :
    (((hi1 ++ l2) ++ l1) ++ l0) =
      (((hi0 ++ l2) ++ l1) ++ l0) + BitVec.ofNat 256 (2^255) := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by norm_num : 2^255 < 2^256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [UnrolledOpsProof.BitVec.toNat_append_eq]
  rw [hhi]
  ring

theorem rawBits_shr1_expected_one (a : Limbs) :
    rawBits (InvertPrimitiveSpecs.asRaw
      (InvertPrimitiveSpecs.shr1WithCarryExpected a 1#u64)) =
      rawBits (InvertPrimitiveSpecs.asRaw
        (InvertPrimitiveSpecs.shr1WithCarryExpected a 0#u64)) +
        BitVec.ofNat 256 (2 ^ 255) := by
  change
    (((((a.val[3].bv >>> 1) ||| (1#64 <<< 63)) ++
        ((a.val[2].bv >>> 1) ||| (a.val[3].bv <<< 63))) ++
        ((a.val[1].bv >>> 1) ||| (a.val[2].bv <<< 63))) ++
        ((a.val[0].bv >>> 1) ||| (a.val[1].bv <<< 63))) =
      (((((a.val[3].bv >>> 1) ||| (0#64 <<< 63)) ++
        ((a.val[2].bv >>> 1) ||| (a.val[3].bv <<< 63))) ++
        ((a.val[1].bv >>> 1) ||| (a.val[2].bv <<< 63))) ++
        ((a.val[0].bv >>> 1) ||| (a.val[1].bv <<< 63))) +
        BitVec.ofNat 256 (2 ^ 255)
  apply high_bit_concat
  · simp only [BitVec.toNat_or, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft]
    norm_num [Nat.shiftLeft_eq]
    have hlow : a.val[3].val / 2 < 2^63 := by
      have ha := a.val[3].hBounds
      norm_num at ha ⊢
      omega
    rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlow 1]
    omega
  · change
      (rawBits (InvertPrimitiveSpecs.asRaw
        (InvertPrimitiveSpecs.shr1WithCarryExpected a 0#u64))).toNat < 2^255
    rw [InvertPrimitiveSpecs.rawBits_shr1_expected,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have ha := (rawBits (InvertPrimitiveSpecs.asRaw a)).isLt
    change (rawBits (InvertPrimitiveSpecs.asRaw a)).toNat < 2^256 at ha
    omega

theorem limbsNat_shr1_expected_one (a : Limbs) :
    N (InvertPrimitiveSpecs.shr1WithCarryExpected a 1#u64) =
      (N a + B4) / 2 := by
  rw [← rawNat_eq_N]
  rw [FieldQuotient.rawNat]
  change
    (rawBits (InvertPrimitiveSpecs.asRaw
      (InvertPrimitiveSpecs.shr1WithCarryExpected a 1#u64))).toNat = _
  rw [rawBits_shr1_expected_one,
    BitVec.toNat_add, BitVec.toNat_ofNat,
    InvertPrimitiveSpecs.rawBits_shr1_expected,
    BitVec.toNat_ushiftRight]
  have ha := N_lt a
  have hraw : (rawBits (InvertPrimitiveSpecs.asRaw a)).toNat = N a := by
    simpa [FieldQuotient.rawNat] using rawNat_eq_N a
  rw [hraw, Nat.shiftRight_eq_div_pow]
  have hpow : (2 ^ 255 : Nat) < 2 ^ 256 := by norm_num
  rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.add_div_of_dvd_left]
  · norm_num [B4]
  · exact ⟨2 ^ 255, by norm_num⟩

@[step] theorem shr1_with_carry_N (a : Limbs) (carry : Std.U64)
    (hc : carry.val ≤ 1) :
    field.shr1_limbs_with_carry a carry ⦃ out =>
      N out = (N a + carry.val * B4) / 2 ⦄ := by
  step with InvertPrimitiveSpecs.shr1_limbs_with_carry_result
  subst out
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc0 | hc1
  · have hcarry : carry = 0#u64 := UScalar.eq_of_val_eq hc0
    subst carry
    simpa [N, InvertPrimitiveSpecs.limbsNat, InvertPrimitiveSpecs.asRaw,
      rawNat_eq_N] using InvertPrimitiveSpecs.limbsNat_shr1_expected a
  · have hcarry : carry = 1#u64 := UScalar.eq_of_val_eq hc1
    subst carry
    simpa using limbsNat_shr1_expected_one a

def oneLimbs : Limbs :=
  Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

@[simp] theorem N_oneLimbs : N oneLimbs = 1 := by
  norm_num [N, oneLimbs, UnrolledOpsProof.limbsNat, Array.make,
    UnrolledOpsProof.B]

theorem eq_oneLimbs_iff_N (a : Limbs) : a = oneLimbs ↔ N a = 1 := by
  constructor
  · rintro rfl
    exact N_oneLimbs
  · intro h
    have hraw :
        FieldQuotient.rawNat ({ limbs := a } : RawFieldElement) =
          FieldQuotient.rawNat ({ limbs := oneLimbs } : RawFieldElement) := by
      rw [rawNat_eq_N, rawNat_eq_N, h, N_oneLimbs]
    have he := CanonicalField.rawNat_injective hraw
    exact congrArg field.FieldElement.limbs he

@[step] theorem is_one_limbs_spec (a : Limbs) :
    field.is_one_limbs a ⦃ b => (b = true ↔ N a = 1) ⦄ := by
  unfold field.is_one_limbs
  step with UnrolledOpsProof.array_u64_eq_spec
  rw [b_post]
  change a = oneLimbs ↔ N a = 1
  exact eq_oneLimbs_iff_N a

@[step] theorem ge_limbs_spec (a b : Limbs) :
    field.ge_limbs a b ⦃ r => (r = true ↔ N b ≤ N a) ⦄ := by
  unfold field.ge_limbs
  step as ⟨out, borrow, hsub, hborrow⟩
  have hsubN : N out + N b = N a + borrow.val * B4 := by
    simpa [N] using hsub
  simp only [decide_eq_true_iff, UScalar.eq_equiv]
  constructor
  · intro hb0
    rw [hb0] at hsubN
    norm_num at hsubN
    omega
  · intro hba
    have hout := N_lt out
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hborrow with hb0 | hb1
    · exact hb0
    · rw [hb1] at hsubN
      norm_num [B4] at hsubN hout ⊢
      omega

@[step] theorem shr1_limbs_N_spec (a : Limbs) :
    field.shr1_limbs a ⦃ out => N out = N a / 2 ⦄ := by
  apply WP.spec_mono (InvertPrimitiveSpecs.shr1_limbs_spec a)
  intro out hout
  simpa [InvertPrimitiveSpecs.limbsNat, InvertPrimitiveSpecs.asRaw,
    rawNat_eq_N] using hout

@[step] theorem half_mod_spec (a : Limbs) (ha : N a < P) :
    field.half_mod a ⦃ out =>
      N out < P ∧ (2 : F) * (N out : F) = (N a : F) ⦄ := by
  unfold field.half_mod
  step with InvertPrimitiveSpecs.is_even_limbs_spec
  have hb : b = true ↔ Even (N a) := by
    simpa [InvertPrimitiveSpecs.limbsNat, InvertPrimitiveSpecs.asRaw,
      rawNat_eq_N] using b_post
  split
  · step as ⟨out, hout⟩
    have heven : Even (N a) := hb.mp (by simp_all)
    have htwo : 2 * N out = N a := by
      rw [hout]
      exact Nat.two_mul_div_two_of_even heven
    constructor
    · omega
    · have hcast := congrArg (fun n : Nat => (n : F)) htwo
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · step as ⟨sum, carry, hsum, hcarry⟩
    have hsumN : N sum + carry.val * B4 = N a + P := by
      have h := hsum
      change N sum + carry.val * B4 = N a + N field.MODULUS at h
      simpa only [N_modulus] using h
    step as ⟨out, hout⟩
    have hoddA : Odd (N a) := Nat.not_even_iff_odd.mp (by
      intro he
      have : b = true := hb.mpr he
      simp_all)
    have hoddP : Odd P := by norm_num [P, Odd]
    have heven : Even (N a + P) := hoddA.add_odd hoddP
    have htwo : 2 * N out = N a + P := by
      rw [hout, hsumN]
      exact Nat.two_mul_div_two_of_even heven
    constructor
    · rw [hout, hsumN]
      apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).2
      omega
    · rw [← Nat.cast_two, ← Nat.cast_mul]
      rw [htwo, Nat.cast_add, ZMod.natCast_self P, add_zero]

@[step] theorem sub_mod_spec (a b : Limbs) (ha : N a < P) (hb : N b < P) :
    field.sub_mod a b ⦃ out =>
      N out < P ∧ (N out : F) = (N a : F) - (N b : F) ⦄ := by
  unfold field.sub_mod
  change UnrolledOpsProof.limbsNat a < P at ha
  change UnrolledOpsProof.limbsNat b < P at hb
  step as ⟨difference, borrow, hdiff, hborrow⟩
  have hdiffN : N difference + N b = N a + borrow.val * B4 := by
    simpa [N] using hdiff
  split
  · have hborrow0 : borrow.val = 0 := by scalar_tac
    rw [hborrow0] at hdiffN
    norm_num at hdiffN
    rw [hborrow0] at hdiff
    norm_num at hdiff
    constructor
    · change UnrolledOpsProof.limbsNat difference < P
      omega
    · have hcast := congrArg (fun n : Nat => (n : F)) hdiff
      simp only [Nat.cast_add] at hcast
      linear_combination hcast
  · have hborrow1 : borrow.val = 1 := by
      scalar_tac
    rw [hborrow1] at hdiffN
    norm_num at hdiffN
    rw [hborrow1] at hdiff
    norm_num at hdiff
    step as ⟨out, carry, hadd, hcarry⟩
    have haddN : N out + carry.val * B4 = N difference + P := by
      have h := hadd
      change N out + carry.val * B4 = N difference + N field.MODULUS at h
      simpa only [N_modulus] using h
    have hdiffBound := UnrolledOpsProof.limbsNat_lt difference
    have houtBound := UnrolledOpsProof.limbsNat_lt out
    norm_num [UnrolledOpsProof.B4] at hdiffBound houtBound
    have hP_lt_B4 : P < B4 := by
      norm_num [FieldQuotient.P, UnrolledOpsProof.B4]
    have hab : UnrolledOpsProof.limbsNat a <
        UnrolledOpsProof.limbsNat b := by
      omega
    have hcarry1 : carry.val = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcarry with hc0 | hc1
      · rw [hc0] at hadd
        norm_num at hadd
        rw [UnrolledOpsProof.limbsNat_modulus] at hadd
        omega
      · exact hc1
    rw [hcarry1] at haddN
    norm_num at haddN
    rw [hcarry1] at hadd
    norm_num at hadd
    rw [UnrolledOpsProof.limbsNat_modulus] at hadd
    have houtEq : UnrolledOpsProof.limbsNat out +
        UnrolledOpsProof.limbsNat b =
        UnrolledOpsProof.limbsNat a + P := by
      omega
    constructor
    · change UnrolledOpsProof.limbsNat out < P
      omega
    · have hcast := congrArg (fun n : Nat => (n : F)) houtEq
      simp only [Nat.cast_add] at hcast
      have hPcast : (P : F) = 0 := ZMod.natCast_self P
      rw [hPcast, add_zero] at hcast
      linear_combination hcast

@[step] theorem is_even_limbs_N_spec (a : Limbs) :
    field.is_even_limbs a ⦃ b => (b = true ↔ Even (N a)) ⦄ := by
  apply WP.spec_mono (InvertPrimitiveSpecs.is_even_limbs_spec a)
  intro b hb
  simpa [InvertPrimitiveSpecs.limbsNat, InvertPrimitiveSpecs.asRaw,
    rawNat_eq_N] using hb

def InnerInv (z : F) (w orig : Nat) (state : Limbs × Limbs) : Prop :=
  0 < N state.1 ∧ N state.2 < P ∧
    (N state.1 : F) = z * (N state.2 : F) ∧
    Nat.Coprime (N state.1) w ∧
    (N state.1 = orig ∨ Even orig) ∧
    N state.1 ≤ orig

def InnerPost (z : F) (w orig : Nat) (state : Limbs × Limbs) : Prop :=
  InnerInv z w orig state ∧ ¬ Even (N state.1)

theorem halve_preserves_relation (z : F) (u x u' x' : Limbs)
    (hu : Even (N u))
    (hu' : N u' = N u / 2)
    (hx' : (2 : F) * (N x' : F) = (N x : F))
    (hrel : (N u : F) = z * (N x : F)) :
    (N u' : F) = z * (N x' : F) := by
  have htwoNat : 2 * N u' = N u := by
    rw [hu']
    exact Nat.two_mul_div_two_of_even hu
  have htwo : (2 : F) * (N u' : F) = (N u : F) := by
    have h := congrArg (fun n : Nat => (n : F)) htwoNat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hdvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp h
    norm_num [P] at hdvd
  apply mul_left_cancel₀ h2
  calc
    (2 : F) * (N u' : F) = (N u : F) := htwo
    _ = z * (N x : F) := hrel
    _ = z * ((2 : F) * (N x' : F)) := by rw [hx']
    _ = (2 : F) * (z * (N x' : F)) := by ring

theorem loop0_body_strong_spec (z : F) (w orig : Nat) (u x : Limbs)
    (hinv : InnerInv z w orig (u, x)) :
    field.invert_canonical_loop0_loop0.body u x ⦃ flow =>
      match flow with
      | .done out => InnerPost z w orig out
      | .cont next => InnerInv z w orig next ∧ N next.1 < N u ⦄ := by
  simp only [InnerInv] at hinv
  rcases hinv with ⟨hu, hx, hrel, hcop, hpath, hle⟩
  unfold field.invert_canonical_loop0_loop0.body
  step with is_even_limbs_N_spec
  split
  · have heven : Even (N u) := b_post.mp (by simp_all)
    step as ⟨u', hu'⟩
    step as ⟨x', hx'bound, hx'rel⟩
    simp only [InnerInv]
    have htwo : 2 ≤ N u := by
      rcases heven with ⟨k, hk⟩
      omega
    have hu'pos : 0 < N u' := by
      rw [hu']
      exact Nat.div_pos (by omega) (by omega)
    have hcop' : Nat.Coprime (N u') w := by
      rw [hu']
      exact hcop.coprime_div_left (even_iff_two_dvd.mp heven)
    have hpath' : N u' = orig ∨ Even orig := by
      right
      rcases hpath with heq | horig
      · simpa [← heq] using heven
      · exact horig
    have hle' : N u' ≤ orig := by
      rw [hu']
      exact (Nat.div_le_self _ _).trans hle
    constructor
    · exact ⟨hu'pos, hx'bound,
        halve_preserves_relation z u x u' x' heven hu' hx'rel hrel,
        hcop', hpath', hle'⟩
    · rw [hu']
      exact Nat.div_lt_self hu (by omega)
  · simp only [InnerPost, InnerInv]
    exact ⟨⟨hu, hx, hrel, hcop, hpath, hle⟩, by
      intro heven
      have : b = true := b_post.mpr heven
      simp_all⟩

theorem first_inner_strong (z : F) (w orig : Nat) (u x : Limbs)
    (hinv : InnerInv z w orig (u, x)) :
    field.invert_canonical_loop0_loop0 u x ⦃ InnerPost z w orig ⦄ := by
  unfold field.invert_canonical_loop0_loop0
  apply loop.spec_decr_nat
    (fun state : Limbs × Limbs => N state.1)
    (InnerInv z w orig) (InnerPost z w orig)
  · intro state hstate
    rcases state with ⟨u, x⟩
    apply WP.spec_mono (loop0_body_strong_spec z w orig u x hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

theorem loop1_body_strong_spec (z : F) (w orig : Nat) (v x : Limbs)
    (hinv : InnerInv z w orig (v, x)) :
    field.invert_canonical_loop0_loop1.body v x ⦃ flow =>
      match flow with
      | .done out => InnerPost z w orig out
      | .cont next => InnerInv z w orig next ∧ N next.1 < N v ⦄ := by
  simp only [InnerInv] at hinv
  rcases hinv with ⟨hv, hx, hrel, hcop, hpath, hle⟩
  unfold field.invert_canonical_loop0_loop1.body
  step with is_even_limbs_N_spec
  split
  · have heven : Even (N v) := b_post.mp (by simp_all)
    step as ⟨v', hv'⟩
    step as ⟨x', hx'bound, hx'rel⟩
    simp only [InnerInv]
    have htwo : 2 ≤ N v := by
      rcases heven with ⟨k, hk⟩
      omega
    have hv'pos : 0 < N v' := by
      rw [hv']
      exact Nat.div_pos (by omega) (by omega)
    have hcop' : Nat.Coprime (N v') w := by
      rw [hv']
      exact hcop.coprime_div_left (even_iff_two_dvd.mp heven)
    have hpath' : N v' = orig ∨ Even orig := by
      right
      rcases hpath with heq | horig
      · simpa [← heq] using heven
      · exact horig
    have hle' : N v' ≤ orig := by
      rw [hv']
      exact (Nat.div_le_self _ _).trans hle
    constructor
    · exact ⟨hv'pos, hx'bound,
        halve_preserves_relation z v x v' x' heven hv' hx'rel hrel,
        hcop', hpath', hle'⟩
    · rw [hv']
      exact Nat.div_lt_self hv (by omega)
  · simp only [InnerPost, InnerInv]
    exact ⟨⟨hv, hx, hrel, hcop, hpath, hle⟩, by
      intro heven
      have : b = true := b_post.mpr heven
      simp_all⟩

theorem second_inner_strong (z : F) (w orig : Nat) (v x : Limbs)
    (hinv : InnerInv z w orig (v, x)) :
    field.invert_canonical_loop0_loop1 v x ⦃ InnerPost z w orig ⦄ := by
  unfold field.invert_canonical_loop0_loop1
  apply loop.spec_decr_nat
    (fun state : Limbs × Limbs => N state.1)
    (InnerInv z w orig) (InnerPost z w orig)
  · intro state hstate
    rcases state with ⟨v, x⟩
    apply WP.spec_mono (loop1_body_strong_spec z w orig v x hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

@[step] theorem sub_limbs_ordered_spec (a b : Limbs) (hba : N b ≤ N a) :
    field.sub_limbs a b ⦃ out borrow =>
      borrow.val = 0 ∧ N out + N b = N a ⦄ := by
  apply WP.spec_mono (UnrolledOpsProof.sub_limbs_spec a b)
  intro result h
  rcases result with ⟨out, borrow⟩
  rcases h with ⟨hsub, hborrow⟩
  have hsubN : N out + N b = N a + borrow.val * B4 := by
    simpa [N] using hsub
  have hout := N_lt out
  have hborrow0 : borrow.val = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hborrow with h0 | h1
    · exact h0
    · rw [h1] at hsubN
      norm_num [UnrolledOpsProof.B4] at hsubN hout ⊢
      omega
  rw [hborrow0] at hsubN
  norm_num at hsubN
  exact ⟨hborrow0, hsubN⟩

theorem reduced_values_ne
    {u v u' v' : Nat}
    (hcop0 : Nat.Coprime u v) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hcop' : Nat.Coprime u' v')
    (hpathU : u' = u ∨ Even u) (hpathV : v' = v ∨ Even v) :
    u' ≠ v' := by
  intro huv
  have hu'one : u' = 1 := by
    apply Nat.eq_one_of_dvd_coprimes hcop' dvd_rfl
    simp [huv]
  have hevenU : Even u := by
    rcases hpathU with heq | heven
    · exact (hu1 (heq.symm.trans hu'one)).elim
    · exact heven
  have hevenV : Even v := by
    rcases hpathV with heq | heven
    · have hv'one : v' = 1 := huv.symm.trans hu'one
      exact (hv1 (heq.symm.trans hv'one)).elim
    · exact heven
  have htwo : (2 : Nat) = 1 := Nat.eq_one_of_dvd_coprimes hcop0
    (even_iff_two_dvd.mp hevenU) (even_iff_two_dvd.mp hevenV)
  omega

abbrev OuterState := Limbs × Limbs × Limbs × Limbs
abbrev OuterOutput := Limbs × Limbs × Limbs

def OuterInv (z : F) : OuterState → Prop
  | (u, v, x1, x2) =>
      0 < N u ∧ 0 < N v ∧
      N x1 < P ∧ N x2 < P ∧
      Nat.Coprime (N u) (N v) ∧
      (N u : F) = z * (N x1 : F) ∧
      (N v : F) = z * (N x2 : F)

def OuterPost (z : F) : OuterOutput → Prop
  | (u, x1, x2) =>
      N x1 < P ∧ N x2 < P ∧
      if N u = 1 then z * (N x1 : F) = 1
      else z * (N x2 : F) = 1

theorem outer_body_spec (z : F) (u v x1 x2 : Limbs)
    (hinv : OuterInv z (u, v, x1, x2)) :
    field.invert_canonical_loop0.body u v x1 x2 ⦃ flow =>
      match flow with
      | .done out => OuterPost z out
      | .cont next =>
          OuterInv z next ∧
          N next.1 + N next.2.1 < N u + N v ⦄ := by
  simp only [OuterInv] at hinv
  rcases hinv with ⟨hu, hv, hx1, hx2, hcop, hrelU, hrelV⟩
  unfold field.invert_canonical_loop0.body
  step with is_one_limbs_spec
  split
  · have huone : N u = 1 := b_post.mp (by simp_all)
    simp only [OuterPost]
    exact ⟨hx1, hx2, by simp [huone, ← hrelU]⟩
  · have hunotone : N u ≠ 1 := by
      intro h
      have : b = true := b_post.mpr h
      simp_all
    step with is_one_limbs_spec
    split
    · have hvone : N v = 1 := b1_post.mp (by simp_all)
      simp only [OuterPost]
      exact ⟨hx1, hx2, by simp [hunotone, hvone, ← hrelV]⟩
    · have hvnotone : N v ≠ 1 := by
        intro h
        have : b1 = true := b1_post.mpr h
        simp_all
      have hi1 : InnerInv z (N v) (N u) (u, x1) :=
        ⟨hu, hx1, hrelU, hcop, Or.inl rfl, le_rfl⟩
      step with first_inner_strong as ⟨u1, x11, hinner1⟩
      simp only [InnerPost, InnerInv] at hinner1
      rcases hinner1 with
        ⟨⟨hu1, hx11, hrelU1, hcopU1V, hpathU, hu1le⟩, hu1odd⟩
      have hi2 : InnerInv z (N u1) (N v) (v, x2) :=
        ⟨hv, hx2, hrelV, hcopU1V.symm, Or.inl rfl, le_rfl⟩
      step with second_inner_strong as ⟨v1, x21, hinner2⟩
      simp only [InnerPost, InnerInv] at hinner2
      rcases hinner2 with
        ⟨⟨hv1, hx21, hrelV1, hcopV1U1, hpathV, hv1le⟩, hv1odd⟩
      have hcopU1V1 : Nat.Coprime (N u1) (N v1) := hcopV1U1.symm
      have hne : N u1 ≠ N v1 :=
        reduced_values_ne hcop hunotone hvnotone hcopU1V1 hpathU hpathV
      step with ge_limbs_spec as ⟨b2, hge⟩
      split
      · have hvule : N v1 ≤ N u1 := hge.mp (by simp_all)
        have hvult : N v1 < N u1 := lt_of_le_of_ne hvule hne.symm
        step with sub_limbs_ordered_spec as ⟨u2, borrow, hborrow0, hsub⟩
        step with sub_mod_spec as ⟨x12, hx12bound, hx12rel⟩
        have hu2eq : N u2 = N u1 - N v1 := by omega
        simp only [OuterInv]
        constructor
        · refine ⟨by omega, hv1, hx12bound, hx21, ?_, ?_, hrelV1⟩
          · rw [hu2eq]
            exact (Nat.coprime_sub_self_left hvule).mpr hcopU1V1
          · have hcast := congrArg (fun n : Nat => (n : F)) hsub
            simp only [Nat.cast_add] at hcast
            rw [hx12rel]
            linear_combination hcast + hrelU1 - hrelV1
        · omega
      · have huvlt : N u1 < N v1 := by
          have hnle : ¬ N v1 ≤ N u1 := by
            intro hle
            have : b2 = true := hge.mpr hle
            simp_all
          omega
        have huvle : N u1 ≤ N v1 := Nat.le_of_lt huvlt
        step with sub_limbs_ordered_spec as ⟨v2, borrow, hborrow0, hsub⟩
        step with sub_mod_spec as ⟨x22, hx22bound, hx22rel⟩
        have hv2eq : N v2 = N v1 - N u1 := by omega
        simp only [OuterInv]
        constructor
        · refine ⟨hu1, by omega, hx11, hx22bound, ?_, hrelU1, ?_⟩
          · rw [hv2eq]
            exact (Nat.coprime_sub_self_right huvle).mpr hcopU1V1
          · have hcast := congrArg (fun n : Nat => (n : F)) hsub
            simp only [Nat.cast_add] at hcast
            rw [hx22rel]
            linear_combination hcast + hrelV1 - hrelU1
        · omega

theorem outer_loop_spec (z : F) (u v x1 x2 : Limbs)
    (hinv : OuterInv z (u, v, x1, x2)) :
    field.invert_canonical_loop0 u v x1 x2 ⦃ OuterPost z ⦄ := by
  unfold field.invert_canonical_loop0
  apply loop.spec_decr_nat
    (fun state : OuterState => N state.1 + N state.2.1)
    (OuterInv z) (OuterPost z)
  · intro state hstate
    rcases state with ⟨u, v, x1, x2⟩
    apply WP.spec_mono (outer_body_spec z u v x1 x2 hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

def zeroLimbs : Limbs := Array.repeat 4#usize 0#u64

@[simp] theorem N_zeroLimbs : N zeroLimbs = 0 := by
  norm_num [zeroLimbs, N, UnrolledOpsProof.limbsNat, Array.repeat,
    UnrolledOpsProof.B]

theorem initial_outer_inv (value : Limbs) (hpos : 0 < N value)
    (hlt : N value < P) :
    OuterInv (N value : F)
      (value, field.MODULUS, oneLimbs, zeroLimbs) := by
  simp only [OuterInv]
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N_modulus]
    norm_num [P]
  · rw [N_oneLimbs]
    norm_num [P]
  · rw [N_zeroLimbs]
    norm_num [P]
  · have hp : Nat.Prime P := by
      simpa [P] using secp256r1_prime
    have hnot : ¬ P ∣ N value := by
      exact Nat.not_dvd_of_pos_of_lt hpos hlt
    rw [N_modulus]
    exact ((hp.coprime_iff_not_dvd).2 hnot).symm
  · rw [N_oneLimbs, Nat.cast_one, mul_one]
  · rw [N_modulus, N_zeroLimbs, Nat.cast_zero, mul_zero]
    exact ZMod.natCast_self P

theorem cast_N_ne_zero (value : Limbs) (hpos : 0 < N value)
    (hlt : N value < P) : (N value : F) ≠ 0 := by
  intro hzero
  have hdvd : P ∣ N value :=
    (ZMod.natCast_eq_zero_iff (N value) P).mp hzero
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

theorem invert_canonical_spec (value : Limbs) (hpos : 0 < N value)
    (hlt : N value < P) :
    field.invert_canonical value ⦃ out =>
      N out < P ∧ (N out : F) = (N value : F)⁻¹ ⦄ := by
  have hinit := initial_outer_inv value hpos hlt
  unfold field.invert_canonical
  change (do
    let (u, x1, x21) ←
      field.invert_canonical_loop0 value field.MODULUS oneLimbs zeroLimbs
    let b ← field.is_one_limbs u
    if b then ok x1 else ok x21) ⦃ out =>
      N out < P ∧ (N out : F) = (N value : F)⁻¹ ⦄
  step with outer_loop_spec as ⟨u, x1, x21, hpost⟩
  simp only [OuterPost] at hpost
  step with is_one_limbs_spec
  have hz := cast_N_ne_zero value hpos hlt
  split
  · have huone : N u = 1 := b_post.mp (by simp_all)
    refine ⟨hpost.1, ?_⟩
    have hmul : (N value : F) * (N x1 : F) = 1 := by
      simpa [huone] using hpost.2.2
    exact ((mul_eq_one_iff_inv_eq₀ hz).mp hmul).symm
  · have hunotone : N u ≠ 1 := by
      intro h
      have : b = true := b_post.mpr h
      simp_all
    refine ⟨hpost.2.1, ?_⟩
    have hmul : (N value : F) * (N x21 : F) = 1 := by
      simpa [hunotone] using hpost.2.2
    exact ((mul_eq_one_iff_inv_eq₀ hz).mp hmul).symm

theorem binary_gcd_obligation :
    InvertRepObligation.BinaryGcdObligation := by
  intro value hpos hlt
  have hpos' : 0 < N value := by
    simpa [InvertRepObligation.limbsNat, rawNat_eq_N] using hpos
  have hlt' : N value < P := by
    simpa [InvertRepObligation.limbsNat, rawNat_eq_N] using hlt
  apply WP.spec_mono (invert_canonical_spec value hpos' hlt')
  intro out hout
  simpa [InvertRepObligation.limbsNat, rawNat_eq_N] using hout

#print axioms binary_gcd_obligation

end Secp256r1.BinaryGcdProof
