import Secp256r1.VerificationApi.Funs
import Secp256r1.FieldQuotient
import Secp256r1.CanonicalField

open Aeneas Aeneas.Std Result ControlFlow Error
open Secp256r1

namespace Secp256r1.MulRefinement

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

abbrev B : ℕ := 2 ^ 64

def limbs4Nat (a : Array Std.U64 4#usize) : ℕ :=
  a.val[0].val + B * a.val[1].val + B^2 * a.val[2].val +
    B^3 * a.val[3].val

def limbs5Nat (a : Array Std.U64 5#usize) : ℕ :=
  a.val[0].val + B * a.val[1].val + B^2 * a.val[2].val +
    B^3 * a.val[3].val + B^4 * a.val[4].val

def limbs8Nat (a : Array Std.U64 8#usize) : ℕ :=
  a.val[0].val + B * a.val[1].val + B^2 * a.val[2].val +
    B^3 * a.val[3].val + B^4 * a.val[4].val +
    B^5 * a.val[5].val + B^6 * a.val[6].val + B^7 * a.val[7].val

def words8Nat (r0 r1 r2 r3 r4 r5 r6 r7 : Std.U64) : ℕ :=
  r0.val + B * r1.val + B^2 * r2.val + B^3 * r3.val +
    B^4 * r4.val + B^5 * r5.val + B^6 * r6.val + B^7 * r7.val

theorem limbs4Nat_modulus : limbs4Nat field.MODULUS = FieldQuotient.P := by
  norm_num [limbs4Nat, field.MODULUS, FieldQuotient.P, B, Array.make]

theorem modulus_lt_B4 : FieldQuotient.P < B ^ 4 := by
  norm_num [FieldQuotient.P, B]

theorem BitVec.toNat_append_eq (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    Nat.shiftLeft_eq_mul_pow]

theorem rawNat_eq_limbs4 (x : FieldQuotient.RawFieldElement) :
    FieldQuotient.rawNat x = limbs4Nat x.limbs := by
  simp only [FieldQuotient.rawNat, FieldQuotient.rawBits,
    BitVec.toNat_append_eq, UScalar.val]
  simp only [limbs4Nat, B, U64.bv_toNat]
  ring

theorem cast_B4_eq_R :
    (((B^4 : ℕ) : FieldQuotient.F)) = FieldQuotient.R := by
  rw [FieldQuotient.R_eq_radix]
  norm_num [B]

theorem limbs4Nat_R2_lt_P :
    limbs4Nat field.R2 < FieldQuotient.P := by
  norm_num [limbs4Nat, field.R2, FieldQuotient.P, B, Array.make]

theorem cast_limbs4Nat_R2_eq_R_sq :
    ((limbs4Nat field.R2 : ℕ) : FieldQuotient.F) =
      FieldQuotient.R * FieldQuotient.R := by
  change ((limbs4Nat field.R2 : ℕ) : ZMod FieldQuotient.P) =
    (FieldQuotient.RNat : ZMod FieldQuotient.P) *
      (FieldQuotient.RNat : ZMod FieldQuotient.P)
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  norm_num [limbs4Nat, field.R2, FieldQuotient.P, FieldQuotient.RNat,
    B, Array.make]

@[step]
theorem mac_spec (a b c carry : Std.U64) :
    field.mac a b c carry ⦃ out =>
      out.1.val + B * out.2.val = a.val + b.val * c.val + carry.val ⦄ := by
  unfold field.mac
  step*
  simp_all [UScalar.cast_val_eq, B, Nat.shiftRight_eq_div_pow]
  have hn : a.val + b.val * c.val + carry.val < B * B := by
    have ha := a.hBounds
    have hb := b.hBounds
    have hc := c.hBounds
    have hcarry := carry.hBounds
    norm_num [B] at ha hb hc hcarry ⊢
    nlinarith
  have hq : (a.val + b.val * c.val + carry.val) / B < B := by
    exact (Nat.div_lt_iff_lt_mul (by norm_num [B])).2 hn
  have hq' : (a.val + b.val * c.val + carry.val) /
      18446744073709551616 < 18446744073709551616 := by
    simpa [B] using hq
  rw [Nat.mod_eq_of_lt hq']
  exact Nat.mod_add_div _ 18446744073709551616

@[step]
theorem adc_spec (a b carry : Std.U64) :
    field.adc a b carry ⦃ out =>
      out.1.val + B * out.2.val = a.val + b.val + carry.val ⦄ := by
  unfold field.adc
  step*
  simp_all [UScalar.cast_val_eq, B, Nat.shiftRight_eq_div_pow]
  have hn : a.val + b.val + carry.val < B * B := by
    have ha := a.hBounds
    have hb := b.hBounds
    have hcarry := carry.hBounds
    norm_num [B] at ha hb hcarry ⊢
    omega
  have hq : (a.val + b.val + carry.val) / B < B := by
    exact (Nat.div_lt_iff_lt_mul (by norm_num [B])).2 hn
  have hq' : (a.val + b.val + carry.val) /
      18446744073709551616 < 18446744073709551616 := by
    simpa [B] using hq
  rw [Nat.mod_eq_of_lt hq']
  exact Nat.mod_add_div _ 18446744073709551616

@[step]
theorem sbb_spec (a b borrow : Std.U64) (hborrow : borrow.val ≤ 1) :
    field.sbb a b borrow ⦃ out =>
      out.2.val ≤ 1 ∧
      a.val + B * out.2.val = out.1.val + b.val + borrow.val ⦄ := by
  unfold field.sbb
  step*
  simp_all [B, Nat.shiftRight_eq_div_pow]
  simp [lift, core.convert.num.FromU64Bool.from]
  have ha := a.hBounds
  have hb := b.hBounds
  have hborrowBounds := borrow.hBounds
  norm_num at ha hb hborrowBounds
  by_cases hle : b.val + borrow.val ≤ a.val
  · have hi5 : i5.val = 0 := by
      rw [i5_post1]
      simp only [U128.size_eq]
      omega
    simp [hi5]
    simp_all [UScalar.cast_val_eq, core.num.U128.wrapping_sub_val_eq,
      U128.size_eq]
    omega
  · have hi5 : i5.val ≠ 0 := by
      rw [i5_post1]
      simp only [U128.size_eq]
      omega
    simp [hi5]
    simp_all [UScalar.cast_val_eq, core.num.U128.wrapping_sub_val_eq,
      U128.size_eq]
    omega

def reduceOnce (n : ℕ) : ℕ :=
  if FieldQuotient.P ≤ n then n - FieldQuotient.P else n

theorem cast_reduceOnce (n : ℕ) :
    ((reduceOnce n : ℕ) : FieldQuotient.F) = (n : FieldQuotient.F) := by
  by_cases h : FieldQuotient.P ≤ n
  · simp only [reduceOnce, h, ↓reduceIte, Nat.cast_sub h]
    simp
  · simp [reduceOnce, h]

@[step]
theorem reduce_wide_spec (value : Array Std.U64 5#usize)
    (hlt : limbs5Nat value < 2 * FieldQuotient.P) :
    field.reduce_wide value ⦃ out =>
      limbs4Nat out = reduceOnce (limbs5Nat value) ∧
      limbs4Nat out < FieldQuotient.P ⦄ := by
  unfold field.reduce_wide
  step*
  all_goals rename_i low4 hbranch
  all_goals
    subst i
    subst i1
    subst i2
    subst i3
    subst i4
    subst i5
    subst i6
    subst i7
    subst i8
    simp only [field.MODULUS, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ] at *
    have hcombined :
        limbs5Nat value + B^5 * borrow4.val =
          (w0.val + B * w1.val + B^2 * w2.val + B^3 * w3.val +
            B^4 * low4.val) + FieldQuotient.P := by
      simp only [limbs5Nat]
      norm_num [B, FieldQuotient.P] at w0_post2 w1_post2 w2_post2 w3_post2 __post2 ⊢
      linear_combination
        w0_post2 + B * w1_post2 + B^2 * w2_post2 +
        B^3 * w3_post2 + B^4 * __post2
  case h1 =>
    have hb4 : borrow4.val = 0 := congrArg UScalar.val hbranch
    have hw0 := w0.hBounds
    have hw1 := w1.hBounds
    have hw2 := w2.hBounds
    have hw3 := w3.hBounds
    have hw4 := low4.hBounds
    have hv0 := value.val[0].hBounds
    have hv1 := value.val[1].hBounds
    have hv2 := value.val[2].hBounds
    have hv3 := value.val[3].hBounds
    have hv4 := value.val[4].hBounds
    simp only [limbs4Nat, limbs5Nat, reduceOnce,
      List.getElem_cons_zero, List.getElem_cons_succ]
    split_ifs with hp
    · constructor
      · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
      · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
    · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
      omega
  case h2 =>
    have hb4ne : borrow4.val ≠ 0 := by
      intro hv
      apply hbranch
      apply UScalar.eq_of_val_eq
      simpa using hv
    have hb4 : borrow4.val = 1 := by omega
    have hw0 := w0.hBounds
    have hw1 := w1.hBounds
    have hw2 := w2.hBounds
    have hw3 := w3.hBounds
    have hw4 := low4.hBounds
    have hv0 := value.val[0].hBounds
    have hv1 := value.val[1].hBounds
    have hv2 := value.val[2].hBounds
    have hv3 := value.val[3].hBounds
    have hv4 := value.val[4].hBounds
    simp only [limbs4Nat, limbs5Nat, reduceOnce,
      List.getElem_cons_zero, List.getElem_cons_succ]
    split_ifs with hp
    · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
      omega
    · constructor
      · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
      · norm_num [B, FieldQuotient.P, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega

set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_reduce_words_spec
    (r0 r1 r2 r3 r4 r5 r6 r7 : Std.U64)
    (hinput : words8Nat r0 r1 r2 r3 r4 r5 r6 r7 <
      FieldQuotient.P * FieldQuotient.P) :
    field.montgomery_reduce_words r0 r1 r2 r3 r4 r5 r6 r7 ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) *
          (((B^4 : ℕ) : FieldQuotient.F)) =
        ((words8Nat r0 r1 r2 r3 r4 r5 r6 r7 : ℕ) : FieldQuotient.F) ⦄ := by
  unfold field.montgomery_reduce_words
  step*
  all_goals
    subst i
    subst i1
    simp only [field.MODULUS, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ] at *
    let T : ℕ := words8Nat r0 r1 r2 r3 r4 r5 r6 r7
    let S1 : ℕ := r11.val + B * r21.val + B^2 * r31.val +
      B^3 * r41.val + B^4 * (r5.val + carry21.val) +
      B^5 * r6.val + B^6 * r7.val
    let S2 : ℕ := r22.val + B * r32.val + B^2 * r42.val +
      B^3 * r51.val + B^4 * (r6.val + carry22.val) + B^5 * r7.val
    let S3 : ℕ := r33.val + B * r43.val + B^2 * r52.val +
      B^3 * r61.val + B^4 * (r7.val + carry23.val)
    let U : ℕ := r44.val + B * r53.val + B^2 * r62.val +
      B^3 * r71.val + B^4 * r8.val
    let q : ℕ := r0.val + B * r11.val + B^2 * r22.val + B^3 * r33.val
    have hs1 : B * S1 = T + FieldQuotient.P * r0.val := by
      dsimp [S1, T, words8Nat]
      norm_num [B, FieldQuotient.P] at r11_post r21_post r31_post r41_post ⊢
      linear_combination
        18446744073709551616 * r11_post +
        340282366920938463463374607431768211456 * r21_post +
        6277101735386680763835789423207666416102355444464034512896 * r31_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r41_post
    have hs2 : B * S2 = S1 + FieldQuotient.P * r11.val := by
      dsimp [S2, S1]
      norm_num [B, FieldQuotient.P] at r22_post r32_post r42_post r51_post ⊢
      linear_combination
        18446744073709551616 * r22_post +
        340282366920938463463374607431768211456 * r32_post +
        6277101735386680763835789423207666416102355444464034512896 * r42_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r51_post
    have hs3 : B * S3 = S2 + FieldQuotient.P * r22.val := by
      dsimp [S3, S2]
      norm_num [B, FieldQuotient.P] at r33_post r43_post r52_post r61_post ⊢
      linear_combination
        18446744073709551616 * r33_post +
        340282366920938463463374607431768211456 * r43_post +
        6277101735386680763835789423207666416102355444464034512896 * r52_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r61_post
    have hs4 : B * U = S3 + FieldQuotient.P * r33.val := by
      dsimp [U, S3]
      norm_num [B, FieldQuotient.P] at r44_post r53_post r62_post r71_post ⊢
      linear_combination
        18446744073709551616 * r44_post +
        340282366920938463463374607431768211456 * r53_post +
        6277101735386680763835789423207666416102355444464034512896 * r62_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r71_post
    have hmont : B^4 * U = T + FieldQuotient.P * q := by
      dsimp [q]
      linear_combination hs1 + B * hs2 + B^2 * hs3 + B^3 * hs4
  case hlt =>
    have hr0 := r0.hBounds
    have hr11 := r11.hBounds
    have hr22 := r22.hBounds
    have hr33 := r33.hBounds
    have hq : q < B^4 := by
      dsimp [q]
      norm_num [B] at hr0 hr11 hr22 hr33 ⊢
      omega
    have hT : T < FieldQuotient.P * FieldQuotient.P := by
      simpa [T] using hinput
    have hU : U < 2 * FieldQuotient.P := by
      norm_num [B, FieldQuotient.P] at hmont hq hT ⊢
      omega
    simpa [U, limbs5Nat, Array.make] using hU
  all_goals
    constructor
    · exact out_post2
    · have hred :
          ((limbs4Nat out : ℕ) : FieldQuotient.F) =
            (U : FieldQuotient.F) := by
        rw [out_post1, cast_reduceOnce]
        congr 1
      have hz := congrArg (fun n : ℕ => (n : FieldQuotient.F)) hmont
      simp only [Nat.cast_mul, Nat.cast_add] at hz
      rw [hred]
      simpa [T, mul_comm] using hz

set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_reduce_spec (input : Array Std.U64 8#usize)
    (hinput : limbs8Nat input < FieldQuotient.P * FieldQuotient.P) :
    field.montgomery_reduce input ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) *
          (((B^4 : ℕ) : FieldQuotient.F)) =
        ((limbs8Nat input : ℕ) : FieldQuotient.F) ⦄ := by
  unfold field.montgomery_reduce
  step*
  all_goals
    subst i
    subst i1
    subst i2
    subst i3
    subst i4
    subst i5
    subst i6
    subst i7
  · simpa [limbs8Nat, words8Nat] using hinput
  · simpa [limbs8Nat, words8Nat] using And.intro out_post1 out_post2

set_option maxHeartbeats 4000000 in
@[step]
theorem from_montgomery_spec (a : Array Std.U64 4#usize)
    (ha : limbs4Nat a < FieldQuotient.P) :
    field.from_montgomery a ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) * FieldQuotient.R =
        ((limbs4Nat a : ℕ) : FieldQuotient.F) ⦄ := by
  unfold field.from_montgomery
  step*
  all_goals
    subst i
    subst i1
    subst i2
    subst i3
  · have ha2 : limbs4Nat a < FieldQuotient.P * FieldQuotient.P := by
      have hP : 1 < FieldQuotient.P := by norm_num [FieldQuotient.P]
      nlinarith
    simpa [limbs8Nat, limbs4Nat, Array.make] using ha2
  · rw [← cast_B4_eq_R]
    simpa [limbs8Nat, limbs4Nat, Array.make] using
      And.intro out_post1 out_post2

set_option maxHeartbeats 4000000 in
@[step]
theorem mul_wide_spec (a b : Array Std.U64 4#usize) :
    field.mul_wide a b ⦃ out =>
      limbs8Nat out = limbs4Nat a * limbs4Nat b ⦄ := by
  unfold field.mul_wide
  step*
  subst i
  subst i1
  subst i2
  subst i3
  subst i4
  subst i5
  subst i6
  subst i7
  simp [*, limbs8Nat, limbs4Nat, B, Array.make]
  linear_combination
    w0_post + 18446744073709551616 * w1_post +
    340282366920938463463374607431768211456 * w2_post +
    6277101735386680763835789423207666416102355444464034512896 * w3_post +
    18446744073709551616 * w11_post +
    340282366920938463463374607431768211456 * w21_post +
    6277101735386680763835789423207666416102355444464034512896 * w31_post +
    115792089237316195423570985008687907853269984665640564039457584007913129639936 * w41_post +
    340282366920938463463374607431768211456 * w22_post +
    6277101735386680763835789423207666416102355444464034512896 * w32_post +
    115792089237316195423570985008687907853269984665640564039457584007913129639936 * w42_post +
    2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 * w51_post +
    6277101735386680763835789423207666416102355444464034512896 * w33_post +
    115792089237316195423570985008687907853269984665640564039457584007913129639936 * w43_post +
    2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 * w52_post +
    39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816 * w61_post

set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_mul_spec (a b : Array Std.U64 4#usize)
    (ha : limbs4Nat a < FieldQuotient.P)
    (hb : limbs4Nat b < FieldQuotient.P) :
    field.montgomery_mul a b ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) *
          (((B^4 : ℕ) : FieldQuotient.F)) =
        ((limbs4Nat a * limbs4Nat b : ℕ) : FieldQuotient.F) ⦄ := by
  unfold field.montgomery_mul
  step*
  constructor
  · exact out_post1
  · rw [a1_post] at out_post2
    exact out_post2

/-- Multiplication by the generated R2 constant converts an ordinary
canonical residue into its canonical Montgomery representative. -/
theorem montgomery_mul_R2_spec (a : Array Std.U64 4#usize)
    (ha : limbs4Nat a < FieldQuotient.P) :
    field.montgomery_mul a field.R2 ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) =
        ((limbs4Nat a : ℕ) : FieldQuotient.F) * FieldQuotient.R ⦄ := by
  apply WP.spec_mono
    (montgomery_mul_spec a field.R2 ha limbs4Nat_R2_lt_P)
  intro out hout
  rcases hout with ⟨hcanonical, hmont⟩
  constructor
  · exact hcanonical
  · apply (mul_right_cancel₀ FieldQuotient.R_ne_zero)
    rw [cast_B4_eq_R] at hmont
    simp only [Nat.cast_mul, cast_limbs4Nat_R2_eq_R_sq] at hmont
    simpa only [mul_assoc] using hmont

set_option maxHeartbeats 4000000 in
theorem verification_mul_spec
    (x y : FieldQuotient.RawFieldElement)
    (hx : FieldQuotient.rawNat x < FieldQuotient.P)
    (hy : FieldQuotient.rawNat y < FieldQuotient.P) :
    field.verification_mul x y ⦃ out =>
      FieldQuotient.rawNat out < FieldQuotient.P ∧
      FieldQuotient.decodeRaw out =
        FieldQuotient.decodeRaw x * FieldQuotient.decodeRaw y ⦄ := by
  rw [rawNat_eq_limbs4] at hx hy
  unfold field.verification_mul
  unfold field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
  step*
  constructor
  · rw [rawNat_eq_limbs4]
    exact a_post1
  · simp only [FieldQuotient.decodeRaw, rawNat_eq_limbs4]
    rw [cast_B4_eq_R] at a_post2
    simp only [Nat.cast_mul] at a_post2
    have hout :
        ((limbs4Nat a : ℕ) : FieldQuotient.F) =
          ((limbs4Nat x.limbs : ℕ) : FieldQuotient.F) *
            ((limbs4Nat y.limbs : ℕ) : FieldQuotient.F) *
              FieldQuotient.R⁻¹ := by
      calc
        ((limbs4Nat a : ℕ) : FieldQuotient.F) =
            (((limbs4Nat a : ℕ) : FieldQuotient.F) * FieldQuotient.R) *
              FieldQuotient.R⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ FieldQuotient.R_ne_zero, mul_one]
        _ = (((limbs4Nat x.limbs : ℕ) : FieldQuotient.F) *
              ((limbs4Nat y.limbs : ℕ) : FieldQuotient.F)) *
                FieldQuotient.R⁻¹ := by rw [a_post2]
    rw [hout]
    ring

theorem verification_mul_eq_rep (x y : CanonicalField.Rep) :
    field.verification_mul x.1 y.1 = ok ((x * y).1) := by
  have hx : FieldQuotient.rawNat x.1 < FieldQuotient.P := x.2
  have hy : FieldQuotient.rawNat y.1 < FieldQuotient.P := y.2
  rcases WP.spec_imp_exists (verification_mul_spec x.1 y.1 hx hy) with
    ⟨out, hrun, hcanonical, hdecode⟩
  have heq : ( ⟨out, hcanonical⟩ : CanonicalField.Rep) = x * y :=
    CanonicalField.eq_mul_of_decode x y out hcanonical hdecode
  have hout : out = (x * y).1 := congrArg Subtype.val heq
  rw [hrun, hout]

end Secp256r1.MulRefinement
