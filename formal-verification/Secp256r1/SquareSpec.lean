import Secp256r1.MulSpec

open Aeneas Aeneas.Std Result ControlFlow Error
open Secp256r1

namespace Secp256r1.SquareRefinement

open MulRefinement

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

@[step]
theorem from_u64_bool_spec (b : Bool) :
    lift (core.convert.num.FromU64Bool.from b) ⦃ out =>
      out.val = if b then 1 else 0 ⦄ := by
  by_cases h : b = true <;> simp [lift, core.convert.num.FromU64Bool.from, h]

theorem bool_word_le_one (b : Bool) (x : Std.U64)
    (hx : x.val = if b = true then 1 else 0) : x.val ≤ 1 := by
  split at hx <;> omega

theorem cast_shr127_le_one (p shifted : Std.U128) (out : Std.U64)
    (hshift : shifted.val = p.val >>> 127)
    (hout : out = UScalar.cast .U64 shifted) : out.val ≤ 1 := by
  have hp := p.hBounds
  have hs : shifted.val ≤ 1 := by
    rw [hshift]
    norm_num [Nat.shiftRight_eq_div_pow] at hp ⊢
    omega
  have ho := congrArg UScalar.val hout
  simp only [UScalar.cast_val_eq] at ho
  norm_num at ho
  rw [ho, Nat.mod_eq_of_lt]
  · exact hs
  · omega

theorem u128_split (x q : Std.U128) (w : Std.U64)
    (hq : q.val = x.val >>> 64)
    (hw : w = UScalar.cast .U64 x) :
    w.val + B * q.val = x.val := by
  have hw' := congrArg UScalar.val hw
  simp only [UScalar.cast_val_eq] at hw'
  norm_num at hw'
  rw [hw', hq]
  norm_num [B, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_add_div x.val 18446744073709551616

theorem shr64_lt_B (x q : Std.U128)
    (hq : q.val = x.val >>> 64) : q.val < B := by
  have hx := x.hBounds
  rw [hq]
  norm_num [Nat.shiftRight_eq_div_pow, B] at hx ⊢
  omega

theorem cast_u64_u128_val (x : Std.U64) (out : Std.U128)
    (hout : out = UScalar.cast .U128 x) : out.val = x.val := by
  have h := congrArg UScalar.val hout
  simpa [UScalar.cast_val_eq] using h

theorem u64_val_lt_B (x : Std.U64) : x.val < B := by
  have hx := x.hBounds
  norm_num [UScalarTy.numBits, B] at hx ⊢
  exact hx

theorem cast_u128_u64_val_of_lt (x : Std.U128) (out : Std.U64)
    (hout : out = UScalar.cast .U64 x) (hx : x.val < B) :
    out.val = x.val := by
  have h := congrArg UScalar.val hout
  simp only [UScalar.cast_val_eq] at h
  norm_num at h
  rw [h, Nat.mod_eq_of_lt]
  simpa [B] using hx

theorem limbs4Nat_lt_B4 (a : Array Std.U64 4#usize) :
    limbs4Nat a < B^4 := by
  have h0 := a.val[0].hBounds
  have h1 := a.val[1].hBounds
  have h2 := a.val[2].hBounds
  have h3 := a.val[3].hBounds
  norm_num [limbs4Nat, B] at h0 h1 h2 h3 ⊢
  omega

theorem doubled_u128_split (p shifted hi : Std.U128) (top : Std.U64)
    (hshift : shifted.val = p.val <<< 1 % U128.size)
    (hhi : hi.val = p.val >>> 127)
    (htop : top = UScalar.cast .U64 hi) :
    shifted.val + B^2 * top.val = 2 * p.val := by
  have hp := p.hBounds
  have htop' := congrArg UScalar.val htop
  simp only [UScalar.cast_val_eq] at htop'
  norm_num at htop'
  norm_num [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    U128.size_eq, B] at hshift hhi hp ⊢
  have hhile : hi.val ≤ 1 := by omega
  have hhilt : hi.val < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hhilt] at htop'
  rw [hshift, htop', hhi]
  omega

theorem overflowing_add_split (x y sum : Std.U128) (overflow : Bool)
    (carry : Std.U64)
    (hsum :
      if x.val + y.val > UScalar.max .U128 then
        sum.val + U128.size = x.val + y.val ∧ overflow = true
      else sum.val = x.val + y.val ∧ overflow = false)
    (hcarry : carry.val = if overflow = true then 1 else 0) :
    sum.val + B^2 * carry.val = x.val + y.val := by
  split at hsum <;>
    simp_all [B, U128.size_eq]

theorem overflowing_add_split_bool (x y sum : Std.U128) (overflow : Bool)
    (hsum :
      if x.val + y.val > UScalar.max .U128 then
        sum.val + U128.size = x.val + y.val ∧ overflow = true
      else sum.val = x.val + y.val ∧ overflow = false) :
    sum.val + B^2 * (if overflow = true then 1 else 0) =
      x.val + y.val := by
  split at hsum <;>
    simp_all [B, U128.size_eq]

theorem combine_u128_halves (low high shifted out : Std.U128)
    (hlow : low.val < B) (hhigh : high.val < B)
    (hshift : shifted.val = high.val <<< 64 % U128.size)
    (hout : out.val = (low ||| shifted).val) :
    out.val = low.val + B * high.val := by
  have hprod : high.val * B < B^2 := by nlinarith
  have hsize : U128.size = B^2 := by
    norm_num [U128.size, U128.numBits, UScalar.size, UScalarTy.numBits, B]
  have hshift' : shifted.val = high.val * B := by
    rw [hshift]
    simp only [Nat.shiftLeft_eq]
    have hlt : high.val * 18446744073709551616 < U128.size := by
      rw [hsize]
      simpa [B] using hprod
    rw [Nat.mod_eq_of_lt hlt]
    simp [B]
  rw [hout, UScalar.val_or, hshift', Nat.or_comm]
  have h_or : high.val * B ||| low.val = high.val * B + low.val := by
    symm
    simpa [Nat.shiftLeft_eq, B] using
      Nat.shiftLeft_add_eq_or_of_lt (i := 64) (by simpa [B] using hlow)
        high.val
  rw [h_or]
  ring


set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_square_spec (a : Array Std.U64 4#usize)
    (ha : limbs4Nat a < FieldQuotient.P) :
    field.montgomery_square a ⦃ out =>
      limbs4Nat out < FieldQuotient.P ∧
      ((limbs4Nat out : ℕ) : FieldQuotient.F) * FieldQuotient.R =
        ((limbs4Nat a * limbs4Nat a : ℕ) : FieldQuotient.F) ⦄ := by
  unfold field.montgomery_square
  step*
  · have hi5 := cast_shr127_le_one p01 i4 i5 i4_post1 i5_post
    have hi7 := bool_word_le_one overflow i7 i7_post
    rw [U64.max_eq]
    omega
  · have hi11 := cast_shr127_le_one p02 i10 i11 i10_post1 i11_post
    have hi13 := bool_word_le_one overflow1 i13 i13_post
    rw [U64.max_eq]
    omega
  · have hi11 := cast_shr127_le_one p02 i10 i11 i10_post1 i11_post
    have hi13 := bool_word_le_one overflow1 i13 i13_post
    have hi15 := bool_word_le_one overflow2 i15 i15_post
    rw [U64.max_eq]
    omega
  · have hi19 := cast_shr127_le_one p03 i18 i19 i18_post1 i19_post
    have hi21 := bool_word_le_one overflow3 i21 i21_post
    rw [U64.max_eq]
    omega
  · have hi19 := cast_shr127_le_one p03 i18 i19 i18_post1 i19_post
    have hi21 := bool_word_le_one overflow3 i21 i21_post
    have hi23 := cast_shr127_le_one p12 i22 i23 i22_post1 i23_post
    rw [U64.max_eq]
    omega
  · have hi19 := cast_shr127_le_one p03 i18 i19 i18_post1 i19_post
    have hi21 := bool_word_le_one overflow3 i21 i21_post
    have hi23 := cast_shr127_le_one p12 i22 i23 i22_post1 i23_post
    have hi25 := bool_word_le_one overflow4 i25 i25_post
    rw [U64.max_eq]
    omega
  · have hi29 := cast_shr127_le_one p13 i28 i29 i28_post1 i29_post
    have hi31 := bool_word_le_one overflow5 i31 i31_post
    rw [U64.max_eq]
    omega
  · have hi29 := cast_shr127_le_one p13 i28 i29 i28_post1 i29_post
    have hi31 := bool_word_le_one overflow5 i31 i31_post
    have hi33 := bool_word_le_one overflow6 i33 i33_post
    rw [U64.max_eq]
    omega
  · have hi37 := cast_shr127_le_one p23 i36 i37 i36_post1 i37_post
    have hi39 := bool_word_le_one overflow7 i39 i39_post
    rw [U64.max_eq]
    omega
  · have ha0 := cast_u64_u128_val i a0 a0_post
    have ha1 := cast_u64_u128_val i1 a1 a1_post
    have ha2 := cast_u64_u128_val i2 a2 a2_post
    have ha3 := cast_u64_u128_val i3 a3 a3_post
    have hw0 := u128_split p00 acc w0 acc_post1 w0_post
    have hd01 := doubled_u128_split p01 i6 i4 i5
      i6_post1 i4_post1 i5_post
    have ho01 := overflowing_add_split acc i6 sum overflow i7
      sum_post i7_post
    have hw1 := u128_split sum acc1 w1 acc1_post1 w1_post
    have hacc1 := shr64_lt_B sum acc1 acc1_post1
    have hi8 := cast_u64_u128_val top1 i8 i8_post
    have hi8B : i8.val < B := by rw [hi8]; exact u64_val_lt_B top1
    have hc1 := combine_u128_halves acc1 i8 i9 acc2 hacc1 hi8B
      i9_post1 acc2_post1
    have hs1 : w1.val + B * acc2.val = acc.val + 2 * p01.val := by
      norm_num [B] at hd01 ho01 hw1 hc1 hi8 top_post top1_post ⊢
      omega

    have hd02 := doubled_u128_split p02 i12 i10 i11
      i12_post1 i10_post1 i11_post
    have ho02 := overflowing_add_split acc2 i12 sum1 overflow1 i13
      sum1_post i13_post
    have ho11 := overflowing_add_split sum1 i14 sum2 overflow2 i15
      sum2_post i15_post
    have hw2 := u128_split sum2 acc3 w2 acc3_post1 w2_post
    have hacc3 := shr64_lt_B sum2 acc3 acc3_post1
    have hi16 := cast_u64_u128_val top4 i16 i16_post
    have hi16B : i16.val < B := by rw [hi16]; exact u64_val_lt_B top4
    have hc2 := combine_u128_halves acc3 i16 i17 acc4 hacc3 hi16B
      i17_post1 acc4_post1
    have hs2 : w2.val + B * acc4.val =
        acc2.val + 2 * p02.val + i14.val := by
      norm_num [B] at hd02 ho02 ho11 hw2 hc2 hi16 top2_post top3_post top4_post ⊢
      omega

    have hd03 := doubled_u128_split p03 i20 i18 i19
      i20_post1 i18_post1 i19_post
    have ho03 := overflowing_add_split acc4 i20 sum3 overflow3 i21
      sum3_post i21_post
    have hd12 := doubled_u128_split p12 i24 i22 i23
      i24_post1 i22_post1 i23_post
    have ho12 := overflowing_add_split sum3 i24 sum4 overflow4 i25
      sum4_post i25_post
    have hw3 := u128_split sum4 acc5 w3 acc5_post1 w3_post
    have hacc5 := shr64_lt_B sum4 acc5 acc5_post1
    have hi26 := cast_u64_u128_val top8 i26 i26_post
    have hi26B : i26.val < B := by rw [hi26]; exact u64_val_lt_B top8
    have hc3 := combine_u128_halves acc5 i26 i27 acc6 hacc5 hi26B
      i27_post1 acc6_post1
    have hs3 : w3.val + B * acc6.val =
        acc4.val + 2 * p03.val + 2 * p12.val := by
      norm_num [B] at hd03 ho03 hd12 ho12 hw3 hc3 hi26 top5_post top6_post top7_post top8_post ⊢
      omega

    have hd13 := doubled_u128_split p13 i30 i28 i29
      i30_post1 i28_post1 i29_post
    have ho13 := overflowing_add_split acc6 i30 sum5 overflow5 i31
      sum5_post i31_post
    have ho22 := overflowing_add_split sum5 i32 sum6 overflow6 i33
      sum6_post i33_post
    have hw4 := u128_split sum6 acc7 w4 acc7_post1 w4_post
    have hacc7 := shr64_lt_B sum6 acc7 acc7_post1
    have hi34 := cast_u64_u128_val top11 i34 i34_post
    have hi34B : i34.val < B := by rw [hi34]; exact u64_val_lt_B top11
    have hc4 := combine_u128_halves acc7 i34 i35 acc8 hacc7 hi34B
      i35_post1 acc8_post1
    have hs4 : w4.val + B * acc8.val =
        acc6.val + 2 * p13.val + i32.val := by
      norm_num [B] at hd13 ho13 ho22 hw4 hc4 hi34 top9_post top10_post top11_post ⊢
      omega

    have hd23 := doubled_u128_split p23 i38 i36 i37
      i38_post1 i36_post1 i37_post
    have ho23 := overflowing_add_split acc8 i38 sum7 overflow7 i39
      sum7_post i39_post
    have hw5 := u128_split sum7 acc9 w5 acc9_post1 w5_post
    have hacc9 := shr64_lt_B sum7 acc9 acc9_post1
    have hi40 := cast_u64_u128_val top13 i40 i40_post
    have hi40B : i40.val < B := by rw [hi40]; exact u64_val_lt_B top13
    have hc5 := combine_u128_halves acc9 i40 i41 acc10 hacc9 hi40B
      i41_post1 acc10_post1
    have hs5 : w5.val + B * acc10.val =
        acc8.val + 2 * p23.val := by
      norm_num [B] at hd23 ho23 hw5 hc5 hi40 top12_post top13_post ⊢
      omega

    have hfinalOverflow := overflowing_add_split_bool acc10 i42 sum8 overflow8
      sum8_post
    have hw6 := u128_split sum8 i43 w6 i43_post1 w6_post
    have hi43B := shr64_lt_B sum8 i43 i43_post1
    have hw7 := cast_u128_u64_val_of_lt i43 w7 w7_post hi43B
    have hs6 : w6.val + B * w7.val +
        B^2 * (if overflow8 = true then 1 else 0) =
        acc10.val + i42.val := by
      norm_num [B] at hfinalOverflow hw6 hw7 ⊢
      omega

    have htotal : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
        B^8 * (if overflow8 = true then 1 else 0) =
        limbs4Nat a * limbs4Nat a := by
      have hpacked : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
          B^8 * (if overflow8 = true then 1 else 0) =
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val := by
        simp only [words8Nat]
        linear_combination
          hw0 + B * hs1 + B^2 * hs2 + B^3 * hs3 +
          B^4 * hs4 + B^5 * hs5 + B^6 * hs6
      have hpoly :
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val =
          limbs4Nat a * limbs4Nat a := by
        rw [p00_post, p01_post, p02_post, i14_post, p03_post, p12_post,
          p13_post, i32_post, p23_post, i42_post]
        rw [ha0, ha1, ha2, ha3, i_post, i1_post, i2_post, i3_post]
        simp only [limbs4Nat]
        ring
      exact hpacked.trans hpoly
    have haB := limbs4Nat_lt_B4 a
    by_contra hover
    have heq : overflow8 = true := by simpa using hover
    simp only [heq, ↓reduceIte] at htotal
    have hge : B^8 ≤ limbs4Nat a * limbs4Nat a := by
      calc
        B^8 ≤ words8Nat w0 w1 w2 w3 w4 w5 w6 w7 + B^8 :=
          Nat.le_add_left _ _
        _ = limbs4Nat a * limbs4Nat a := htotal
    have hle : limbs4Nat a * limbs4Nat a ≤
        limbs4Nat a * B^4 :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt haB)
    have hlt : limbs4Nat a * B^4 < B^4 * B^4 :=
      (Nat.mul_lt_mul_right (by norm_num [B] : 0 < B^4)).2 haB
    have hsquare : limbs4Nat a * limbs4Nat a < B^8 := by
      rw [show B^8 = B^4 * B^4 by ring]
      exact lt_of_le_of_lt hle hlt
    exact (not_lt_of_ge hge) hsquare
  · have ha0 := cast_u64_u128_val i a0 a0_post
    have ha1 := cast_u64_u128_val i1 a1 a1_post
    have ha2 := cast_u64_u128_val i2 a2 a2_post
    have ha3 := cast_u64_u128_val i3 a3 a3_post
    have hw0 := u128_split p00 acc w0 acc_post1 w0_post
    have hd01 := doubled_u128_split p01 i6 i4 i5
      i6_post1 i4_post1 i5_post
    have ho01 := overflowing_add_split acc i6 sum overflow i7
      sum_post i7_post
    have hw1 := u128_split sum acc1 w1 acc1_post1 w1_post
    have hacc1 := shr64_lt_B sum acc1 acc1_post1
    have hi8 := cast_u64_u128_val top1 i8 i8_post
    have hi8B : i8.val < B := by rw [hi8]; exact u64_val_lt_B top1
    have hc1 := combine_u128_halves acc1 i8 i9 acc2 hacc1 hi8B
      i9_post1 acc2_post1
    have hs1 : w1.val + B * acc2.val = acc.val + 2 * p01.val := by
      norm_num [B] at hd01 ho01 hw1 hc1 hi8 top_post top1_post ⊢
      omega

    have hd02 := doubled_u128_split p02 i12 i10 i11
      i12_post1 i10_post1 i11_post
    have ho02 := overflowing_add_split acc2 i12 sum1 overflow1 i13
      sum1_post i13_post
    have ho11 := overflowing_add_split sum1 i14 sum2 overflow2 i15
      sum2_post i15_post
    have hw2 := u128_split sum2 acc3 w2 acc3_post1 w2_post
    have hacc3 := shr64_lt_B sum2 acc3 acc3_post1
    have hi16 := cast_u64_u128_val top4 i16 i16_post
    have hi16B : i16.val < B := by rw [hi16]; exact u64_val_lt_B top4
    have hc2 := combine_u128_halves acc3 i16 i17 acc4 hacc3 hi16B
      i17_post1 acc4_post1
    have hs2 : w2.val + B * acc4.val =
        acc2.val + 2 * p02.val + i14.val := by
      norm_num [B] at hd02 ho02 ho11 hw2 hc2 hi16 top2_post top3_post top4_post ⊢
      omega

    have hd03 := doubled_u128_split p03 i20 i18 i19
      i20_post1 i18_post1 i19_post
    have ho03 := overflowing_add_split acc4 i20 sum3 overflow3 i21
      sum3_post i21_post
    have hd12 := doubled_u128_split p12 i24 i22 i23
      i24_post1 i22_post1 i23_post
    have ho12 := overflowing_add_split sum3 i24 sum4 overflow4 i25
      sum4_post i25_post
    have hw3 := u128_split sum4 acc5 w3 acc5_post1 w3_post
    have hacc5 := shr64_lt_B sum4 acc5 acc5_post1
    have hi26 := cast_u64_u128_val top8 i26 i26_post
    have hi26B : i26.val < B := by rw [hi26]; exact u64_val_lt_B top8
    have hc3 := combine_u128_halves acc5 i26 i27 acc6 hacc5 hi26B
      i27_post1 acc6_post1
    have hs3 : w3.val + B * acc6.val =
        acc4.val + 2 * p03.val + 2 * p12.val := by
      norm_num [B] at hd03 ho03 hd12 ho12 hw3 hc3 hi26 top5_post top6_post top7_post top8_post ⊢
      omega

    have hd13 := doubled_u128_split p13 i30 i28 i29
      i30_post1 i28_post1 i29_post
    have ho13 := overflowing_add_split acc6 i30 sum5 overflow5 i31
      sum5_post i31_post
    have ho22 := overflowing_add_split sum5 i32 sum6 overflow6 i33
      sum6_post i33_post
    have hw4 := u128_split sum6 acc7 w4 acc7_post1 w4_post
    have hacc7 := shr64_lt_B sum6 acc7 acc7_post1
    have hi34 := cast_u64_u128_val top11 i34 i34_post
    have hi34B : i34.val < B := by rw [hi34]; exact u64_val_lt_B top11
    have hc4 := combine_u128_halves acc7 i34 i35 acc8 hacc7 hi34B
      i35_post1 acc8_post1
    have hs4 : w4.val + B * acc8.val =
        acc6.val + 2 * p13.val + i32.val := by
      norm_num [B] at hd13 ho13 ho22 hw4 hc4 hi34 top9_post top10_post top11_post ⊢
      omega

    have hd23 := doubled_u128_split p23 i38 i36 i37
      i38_post1 i36_post1 i37_post
    have ho23 := overflowing_add_split acc8 i38 sum7 overflow7 i39
      sum7_post i39_post
    have hw5 := u128_split sum7 acc9 w5 acc9_post1 w5_post
    have hacc9 := shr64_lt_B sum7 acc9 acc9_post1
    have hi40 := cast_u64_u128_val top13 i40 i40_post
    have hi40B : i40.val < B := by rw [hi40]; exact u64_val_lt_B top13
    have hc5 := combine_u128_halves acc9 i40 i41 acc10 hacc9 hi40B
      i41_post1 acc10_post1
    have hs5 : w5.val + B * acc10.val =
        acc8.val + 2 * p23.val := by
      norm_num [B] at hd23 ho23 hw5 hc5 hi40 top12_post top13_post ⊢
      omega

    have hfinalOverflow := overflowing_add_split_bool acc10 i42 sum8 overflow8
      sum8_post
    have hw6 := u128_split sum8 i43 w6 i43_post1 w6_post
    have hi43B := shr64_lt_B sum8 i43 i43_post1
    have hw7 := cast_u128_u64_val_of_lt i43 w7 w7_post hi43B
    have hs6 : w6.val + B * w7.val +
        B^2 * (if overflow8 = true then 1 else 0) =
        acc10.val + i42.val := by
      norm_num [B] at hfinalOverflow hw6 hw7 ⊢
      omega

    have htotal : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
        B^8 * (if overflow8 = true then 1 else 0) =
        limbs4Nat a * limbs4Nat a := by
      have hpacked : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
          B^8 * (if overflow8 = true then 1 else 0) =
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val := by
        simp only [words8Nat]
        linear_combination
          hw0 + B * hs1 + B^2 * hs2 + B^3 * hs3 +
          B^4 * hs4 + B^5 * hs5 + B^6 * hs6
      have hpoly :
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val =
          limbs4Nat a * limbs4Nat a := by
        rw [p00_post, p01_post, p02_post, i14_post, p03_post, p12_post,
          p13_post, i32_post, p23_post, i42_post]
        rw [ha0, ha1, ha2, ha3, i_post, i1_post, i2_post, i3_post]
        simp only [limbs4Nat]
        ring
      exact hpacked.trans hpoly
    have hwords : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 =
        limbs4Nat a * limbs4Nat a := by
      simpa only [if_neg ‹overflow8 ≠ true›, Nat.mul_zero, Nat.add_zero] using
        htotal
    rw [hwords]
    have hP : 0 < FieldQuotient.P :=
      lt_of_le_of_lt (Nat.zero_le _) ha
    have hle : limbs4Nat a * limbs4Nat a ≤
        limbs4Nat a * FieldQuotient.P :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt ha)
    have hlt : limbs4Nat a * FieldQuotient.P <
        FieldQuotient.P * FieldQuotient.P :=
      (Nat.mul_lt_mul_right hP).2 ha
    exact lt_of_le_of_lt hle hlt
  · have ha0 := cast_u64_u128_val i a0 a0_post
    have ha1 := cast_u64_u128_val i1 a1 a1_post
    have ha2 := cast_u64_u128_val i2 a2 a2_post
    have ha3 := cast_u64_u128_val i3 a3 a3_post
    have hw0 := u128_split p00 acc w0 acc_post1 w0_post
    have hd01 := doubled_u128_split p01 i6 i4 i5
      i6_post1 i4_post1 i5_post
    have ho01 := overflowing_add_split acc i6 sum overflow i7
      sum_post i7_post
    have hw1 := u128_split sum acc1 w1 acc1_post1 w1_post
    have hacc1 := shr64_lt_B sum acc1 acc1_post1
    have hi8 := cast_u64_u128_val top1 i8 i8_post
    have hi8B : i8.val < B := by rw [hi8]; exact u64_val_lt_B top1
    have hc1 := combine_u128_halves acc1 i8 i9 acc2 hacc1 hi8B
      i9_post1 acc2_post1
    have hs1 : w1.val + B * acc2.val = acc.val + 2 * p01.val := by
      norm_num [B] at hd01 ho01 hw1 hc1 hi8 top_post top1_post ⊢
      omega

    have hd02 := doubled_u128_split p02 i12 i10 i11
      i12_post1 i10_post1 i11_post
    have ho02 := overflowing_add_split acc2 i12 sum1 overflow1 i13
      sum1_post i13_post
    have ho11 := overflowing_add_split sum1 i14 sum2 overflow2 i15
      sum2_post i15_post
    have hw2 := u128_split sum2 acc3 w2 acc3_post1 w2_post
    have hacc3 := shr64_lt_B sum2 acc3 acc3_post1
    have hi16 := cast_u64_u128_val top4 i16 i16_post
    have hi16B : i16.val < B := by rw [hi16]; exact u64_val_lt_B top4
    have hc2 := combine_u128_halves acc3 i16 i17 acc4 hacc3 hi16B
      i17_post1 acc4_post1
    have hs2 : w2.val + B * acc4.val =
        acc2.val + 2 * p02.val + i14.val := by
      norm_num [B] at hd02 ho02 ho11 hw2 hc2 hi16 top2_post top3_post top4_post ⊢
      omega

    have hd03 := doubled_u128_split p03 i20 i18 i19
      i20_post1 i18_post1 i19_post
    have ho03 := overflowing_add_split acc4 i20 sum3 overflow3 i21
      sum3_post i21_post
    have hd12 := doubled_u128_split p12 i24 i22 i23
      i24_post1 i22_post1 i23_post
    have ho12 := overflowing_add_split sum3 i24 sum4 overflow4 i25
      sum4_post i25_post
    have hw3 := u128_split sum4 acc5 w3 acc5_post1 w3_post
    have hacc5 := shr64_lt_B sum4 acc5 acc5_post1
    have hi26 := cast_u64_u128_val top8 i26 i26_post
    have hi26B : i26.val < B := by rw [hi26]; exact u64_val_lt_B top8
    have hc3 := combine_u128_halves acc5 i26 i27 acc6 hacc5 hi26B
      i27_post1 acc6_post1
    have hs3 : w3.val + B * acc6.val =
        acc4.val + 2 * p03.val + 2 * p12.val := by
      norm_num [B] at hd03 ho03 hd12 ho12 hw3 hc3 hi26 top5_post top6_post top7_post top8_post ⊢
      omega

    have hd13 := doubled_u128_split p13 i30 i28 i29
      i30_post1 i28_post1 i29_post
    have ho13 := overflowing_add_split acc6 i30 sum5 overflow5 i31
      sum5_post i31_post
    have ho22 := overflowing_add_split sum5 i32 sum6 overflow6 i33
      sum6_post i33_post
    have hw4 := u128_split sum6 acc7 w4 acc7_post1 w4_post
    have hacc7 := shr64_lt_B sum6 acc7 acc7_post1
    have hi34 := cast_u64_u128_val top11 i34 i34_post
    have hi34B : i34.val < B := by rw [hi34]; exact u64_val_lt_B top11
    have hc4 := combine_u128_halves acc7 i34 i35 acc8 hacc7 hi34B
      i35_post1 acc8_post1
    have hs4 : w4.val + B * acc8.val =
        acc6.val + 2 * p13.val + i32.val := by
      norm_num [B] at hd13 ho13 ho22 hw4 hc4 hi34 top9_post top10_post top11_post ⊢
      omega

    have hd23 := doubled_u128_split p23 i38 i36 i37
      i38_post1 i36_post1 i37_post
    have ho23 := overflowing_add_split acc8 i38 sum7 overflow7 i39
      sum7_post i39_post
    have hw5 := u128_split sum7 acc9 w5 acc9_post1 w5_post
    have hacc9 := shr64_lt_B sum7 acc9 acc9_post1
    have hi40 := cast_u64_u128_val top13 i40 i40_post
    have hi40B : i40.val < B := by rw [hi40]; exact u64_val_lt_B top13
    have hc5 := combine_u128_halves acc9 i40 i41 acc10 hacc9 hi40B
      i41_post1 acc10_post1
    have hs5 : w5.val + B * acc10.val =
        acc8.val + 2 * p23.val := by
      norm_num [B] at hd23 ho23 hw5 hc5 hi40 top12_post top13_post ⊢
      omega

    have hfinalOverflow := overflowing_add_split_bool acc10 i42 sum8 overflow8
      sum8_post
    have hw6 := u128_split sum8 i43 w6 i43_post1 w6_post
    have hi43B := shr64_lt_B sum8 i43 i43_post1
    have hw7 := cast_u128_u64_val_of_lt i43 w7 w7_post hi43B
    have hs6 : w6.val + B * w7.val +
        B^2 * (if overflow8 = true then 1 else 0) =
        acc10.val + i42.val := by
      norm_num [B] at hfinalOverflow hw6 hw7 ⊢
      omega

    have htotal : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
        B^8 * (if overflow8 = true then 1 else 0) =
        limbs4Nat a * limbs4Nat a := by
      have hpacked : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 +
          B^8 * (if overflow8 = true then 1 else 0) =
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val := by
        simp only [words8Nat]
        linear_combination
          hw0 + B * hs1 + B^2 * hs2 + B^3 * hs3 +
          B^4 * hs4 + B^5 * hs5 + B^6 * hs6
      have hpoly :
          p00.val + 2 * B * p01.val +
          B^2 * (2 * p02.val + i14.val) +
          B^3 * (2 * p03.val + 2 * p12.val) +
          B^4 * (2 * p13.val + i32.val) +
          B^5 * (2 * p23.val) + B^6 * i42.val =
          limbs4Nat a * limbs4Nat a := by
        rw [p00_post, p01_post, p02_post, i14_post, p03_post, p12_post,
          p13_post, i32_post, p23_post, i42_post]
        rw [ha0, ha1, ha2, ha3, i_post, i1_post, i2_post, i3_post]
        simp only [limbs4Nat]
        ring
      exact hpacked.trans hpoly
    have hwords : words8Nat w0 w1 w2 w3 w4 w5 w6 w7 =
        limbs4Nat a * limbs4Nat a := by
      simpa only [if_neg ‹overflow8 ≠ true›, Nat.mul_zero, Nat.add_zero] using
        htotal
    constructor
    · exact out_post1
    · rw [← cast_B4_eq_R, ← hwords]
      exact out_post2

set_option maxHeartbeats 4000000 in
theorem field_square_spec
    (x : FieldQuotient.RawFieldElement)
    (hx : FieldQuotient.rawNat x < FieldQuotient.P) :
    field.FieldElement.square x ⦃ out =>
      FieldQuotient.rawNat out < FieldQuotient.P ∧
      FieldQuotient.decodeRaw out =
        FieldQuotient.decodeRaw x * FieldQuotient.decodeRaw x ⦄ := by
  rw [rawNat_eq_limbs4] at hx
  unfold field.FieldElement.square
  step*
  constructor
  · rw [rawNat_eq_limbs4]
    exact a_post1
  · simp only [FieldQuotient.decodeRaw, rawNat_eq_limbs4]
    simp only [Nat.cast_mul] at a_post2
    have hout :
        ((limbs4Nat a : ℕ) : FieldQuotient.F) =
          ((limbs4Nat x.limbs : ℕ) : FieldQuotient.F) *
            ((limbs4Nat x.limbs : ℕ) : FieldQuotient.F) *
              FieldQuotient.R⁻¹ := by
      calc
        ((limbs4Nat a : ℕ) : FieldQuotient.F) =
            (((limbs4Nat a : ℕ) : FieldQuotient.F) * FieldQuotient.R) *
              FieldQuotient.R⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ FieldQuotient.R_ne_zero, mul_one]
        _ = (((limbs4Nat x.limbs : ℕ) : FieldQuotient.F) *
              ((limbs4Nat x.limbs : ℕ) : FieldQuotient.F)) *
                FieldQuotient.R⁻¹ := by rw [a_post2]
    rw [hout]
    ring

theorem field_square_eq_rep (x : CanonicalField.Rep) :
    field.FieldElement.square x.1 = ok ((x * x).1) := by
  have hx : FieldQuotient.rawNat x.1 < FieldQuotient.P := x.2
  rcases WP.spec_imp_exists (field_square_spec x.1 hx) with
    ⟨out, hrun, hcanonical, hdecode⟩
  have heq : (⟨out, hcanonical⟩ : CanonicalField.Rep) = x * x :=
    CanonicalField.eq_mul_of_decode x x out hcanonical hdecode
  have hout : out = (x * x).1 := congrArg Subtype.val heq
  rw [hrun, hout]

/-! ## Axiom audit -/

#print axioms montgomery_square_spec
#print axioms field_square_spec
#print axioms field_square_eq_rep

end Secp256r1.SquareRefinement
