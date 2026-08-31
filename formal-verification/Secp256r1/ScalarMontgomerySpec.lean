import Secp256r1.ScalarSerializationApi.Funs
import Mathlib

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1ScalarSerialization.ScalarMontgomerySpec

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

abbrev B : ℕ := 2 ^ 64

/-- The SEC 2 / NIST P-256 scalar order. -/
abbrev N : ℕ :=
  115792089210356248762697446949407573529996955224135760342422259061068512044369

/-- Modular arithmetic is used only as a specification ring; no primality
assumption is needed by the Montgomery proof. -/
abbrev F := ZMod N

/-- `2^256 mod N`, the scalar Montgomery radix. -/
abbrev RNat : ℕ :=
  26959946660873538059280334323273029441504803697035324946844617595567

abbrev R : F := (RNat : F)

theorem rNat_eq_two_pow_mod : RNat = 2 ^ 256 % N := by
  norm_num [RNat, N]

theorem R_eq_radix : R = (2 : F) ^ 256 := by
  change (RNat : F) = (2 : F) ^ 256
  calc
    (RNat : F) = ((2 ^ 256 % N : ℕ) : F) :=
      congrArg (fun n : ℕ => (n : F)) rNat_eq_two_pow_mod
    _ = ((2 ^ 256 : ℕ) : F) := ZMod.natCast_mod _ _
    _ = (2 : F) ^ 256 := Nat.cast_pow 2 256

/-- The radix is invertible modulo the odd scalar order.  This is the only
property needed for cancellation; scalar-order primality is not assumed. -/
theorem R_isUnit : IsUnit R := by
  rw [R_eq_radix]
  apply IsUnit.pow
  apply (ZMod.isUnit_iff_coprime 2 N).2
  norm_num [N, Nat.Coprime]

abbrev N0 : ℕ := 17562291160714782033
abbrev NInv : ℕ := 14758798090332847183

/-- The low-word cancellation used by every scalar Montgomery-reduction
round: `NInv` is `-N₀⁻¹ mod 2^64`. -/
theorem montgomery_cancel_mod (r : ℕ) :
    r + ((r * NInv) % B) * N0 ≡ 0 [MOD B] := by
  calc
    r + ((r * NInv) % B) * N0 ≡
        r + (r * NInv) * N0 [MOD B] :=
      Nat.ModEq.rfl.add ((Nat.mod_modEq _ _).mul_right N0)
    _ = r * (1 + NInv * N0) := by ring
    _ ≡ r * 0 [MOD B] := by
      apply Nat.ModEq.mul_left
      norm_num [Nat.ModEq, NInv, N0, B]
    _ = 0 := by simp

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

theorem limbs4Nat_lt_B4 (a : Array Std.U64 4#usize) :
    limbs4Nat a < B ^ 4 := by
  have h0 := a.val[0].hBounds
  have h1 := a.val[1].hBounds
  have h2 := a.val[2].hBounds
  have h3 := a.val[3].hBounds
  norm_num [limbs4Nat, B] at h0 h1 h2 h3 ⊢
  omega

theorem limbs4Nat_injective : Function.Injective limbs4Nat := by
  intro a b hab
  have ha0 := a.val[0].hBounds
  have ha1 := a.val[1].hBounds
  have ha2 := a.val[2].hBounds
  have ha3 := a.val[3].hBounds
  have hb0 := b.val[0].hBounds
  have hb1 := b.val[1].hBounds
  have hb2 := b.val[2].hBounds
  have hb3 := b.val[3].hBounds
  norm_num [limbs4Nat, B] at hab ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have h3 : a.val[3].val = b.val[3].val := by omega
  have h2 : a.val[2].val = b.val[2].val := by omega
  have h1 : a.val[1].val = b.val[1].val := by omega
  have h0 : a.val[0].val = b.val[0].val := by omega
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i hia hib
    have hi : i < 4 := by simpa using hia
    interval_cases i <;> apply UScalar.eq_of_val_eq
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem limbs4Nat_modulus : limbs4Nat scalar.MODULUS = N := by
  norm_num [limbs4Nat, scalar.MODULUS, N, B, Array.make]

theorem modulus_lt_B4 : N < B ^ 4 := by
  norm_num [N, B]

theorem cast_B4_eq_R :
    (((B^4 : ℕ) : F)) = R := by
  rw [R_eq_radix]
  norm_num [B]

theorem limbs4Nat_R2_lt_N :
    limbs4Nat scalar.R2 < N := by
  norm_num [limbs4Nat, scalar.R2, N, B, Array.make]

theorem cast_limbs4Nat_R2_eq_R_sq :
    ((limbs4Nat scalar.R2 : ℕ) : F) =
      R * R := by
  change ((limbs4Nat scalar.R2 : ℕ) : ZMod N) =
    (RNat : ZMod N) *
      (RNat : ZMod N)
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  norm_num [limbs4Nat, scalar.R2, N, RNat,
    B, Array.make]

@[step]
theorem mac_spec (a b c carry : Std.U64) :
    scalar.mac a b c carry ⦃ out =>
      out.1.val + B * out.2.val = a.val + b.val * c.val + carry.val ⦄ := by
  unfold scalar.mac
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
    scalar.adc a b carry ⦃ out =>
      out.1.val + B * out.2.val = a.val + b.val + carry.val ⦄ := by
  unfold scalar.adc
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
    scalar.sbb a b borrow ⦃ out =>
      out.2.val ≤ 1 ∧
      a.val + B * out.2.val = out.1.val + b.val + borrow.val ⦄ := by
  unfold scalar.sbb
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
  if N ≤ n then n - N else n

theorem cast_reduceOnce (n : ℕ) :
    ((reduceOnce n : ℕ) : F) = (n : F) := by
  by_cases h : N ≤ n
  · simp only [reduceOnce, h, ↓reduceIte, Nat.cast_sub h]
    simp
  · simp [reduceOnce, h]

@[step]
theorem reduce_wide_spec (value : Array Std.U64 5#usize)
    (hlt : limbs5Nat value < 2 * N) :
    scalar.reduce_wide value ⦃ out =>
      limbs4Nat out = reduceOnce (limbs5Nat value) ∧
      limbs4Nat out < N ⦄ := by
  unfold scalar.reduce_wide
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
    simp only [scalar.MODULUS, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ] at *
    have hcombined :
        limbs5Nat value + B^5 * borrow4.val =
          (w0.val + B * w1.val + B^2 * w2.val + B^3 * w3.val +
            B^4 * low4.val) + N := by
      simp only [limbs5Nat]
      norm_num [B, N] at w0_post2 w1_post2 w2_post2 w3_post2 __post2 ⊢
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
      · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
      · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
    · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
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
    · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
      omega
    · constructor
      · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega
      · norm_num [B, N, limbs5Nat] at hcombined hlt hw0 hw1 hw2 hw3 hw4 hv0 hv1 hv2 hv3 hv4 hb4 hp ⊢
        omega

set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_reduce_words_spec
    (r0 r1 r2 r3 r4 r5 r6 r7 : Std.U64)
    (hinput : words8Nat r0 r1 r2 r3 r4 r5 r6 r7 <
      N * N) :
    scalar.montgomery_reduce_words r0 r1 r2 r3 r4 r5 r6 r7 ⦃ out =>
      limbs4Nat out < N ∧
      ((limbs4Nat out : ℕ) : F) *
          (((B^4 : ℕ) : F)) =
        ((words8Nat r0 r1 r2 r3 r4 r5 r6 r7 : ℕ) : F) ⦄ := by
  unfold scalar.montgomery_reduce_words
  step*
  all_goals
    subst i
    subst i1
    simp only [scalar.MODULUS, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ] at *
    try subst i2
    try subst i3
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
    let q : ℕ := k.val + B * k1.val + B^2 * k2.val + B^3 * k3.val
    obtain ⟨cancel0, hmac0⟩ : ∃ cancel0 : Std.U64,
        cancel0.val + B * carry.val = r0.val + k.val * N0 := by
      aesop
    obtain ⟨cancel1, hmac1⟩ : ∃ cancel1 : Std.U64,
        cancel1.val + B * carry4.val = r11.val + k1.val * N0 := by
      aesop
    obtain ⟨cancel2, hmac2⟩ : ∃ cancel2 : Std.U64,
        cancel2.val + B * carry8.val = r22.val + k2.val * N0 := by
      aesop
    obtain ⟨cancel3, hmac3⟩ : ∃ cancel3 : Std.U64,
        cancel3.val + B * carry12.val = r33.val + k3.val * N0 := by
      aesop
    have hk0 : k.val = (r0.val * NInv) % B := by
      rw [k_post]
      simp [scalar.MODULUS_INV, NInv, B, U64.size_eq]
    have hk1 : k1.val = (r11.val * NInv) % B := by
      rw [k1_post]
      simp [scalar.MODULUS_INV, NInv, B, U64.size_eq]
    have hk2 : k2.val = (r22.val * NInv) % B := by
      rw [k2_post]
      simp [scalar.MODULUS_INV, NInv, B, U64.size_eq]
    have hk3 : k3.val = (r33.val * NInv) % B := by
      rw [k3_post]
      simp [scalar.MODULUS_INV, NInv, B, U64.size_eq]
    have hcancel0 : cancel0.val = 0 := by
      have hmod : (r0.val + k.val * N0) % B = 0 := by
        rw [hk0]
        exact montgomery_cancel_mod r0.val
      have h := congrArg (fun n : ℕ => n % B) hmac0
      dsimp at h
      rw [hmod] at h
      have hc := cancel0.hBounds
      norm_num [B] at hc
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc, B] using h
    have hcancel1 : cancel1.val = 0 := by
      have hmod : (r11.val + k1.val * N0) % B = 0 := by
        rw [hk1]
        exact montgomery_cancel_mod r11.val
      have h := congrArg (fun n : ℕ => n % B) hmac1
      dsimp at h
      rw [hmod] at h
      have hc := cancel1.hBounds
      norm_num [B] at hc
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc, B] using h
    have hcancel2 : cancel2.val = 0 := by
      have hmod : (r22.val + k2.val * N0) % B = 0 := by
        rw [hk2]
        exact montgomery_cancel_mod r22.val
      have h := congrArg (fun n : ℕ => n % B) hmac2
      dsimp at h
      rw [hmod] at h
      have hc := cancel2.hBounds
      norm_num [B] at hc
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc, B] using h
    have hcancel3 : cancel3.val = 0 := by
      have hmod : (r33.val + k3.val * N0) % B = 0 := by
        rw [hk3]
        exact montgomery_cancel_mod r33.val
      have h := congrArg (fun n : ℕ => n % B) hmac3
      dsimp at h
      rw [hmod] at h
      have hc := cancel3.hBounds
      norm_num [B] at hc
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc, B] using h
    have hs1 : B * S1 = T + N * k.val := by
      dsimp [S1, T, words8Nat]
      norm_num [B, N, N0, hcancel0] at hmac0 r11_post r21_post r31_post r41_post ⊢
      linear_combination
        hmac0 + 18446744073709551616 * r11_post +
        340282366920938463463374607431768211456 * r21_post +
        6277101735386680763835789423207666416102355444464034512896 * r31_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r41_post
    have hs2 : B * S2 = S1 + N * k1.val := by
      dsimp [S2, S1]
      norm_num [B, N, N0, hcancel1] at hmac1 r22_post r32_post r42_post r51_post ⊢
      linear_combination
        hmac1 + 18446744073709551616 * r22_post +
        340282366920938463463374607431768211456 * r32_post +
        6277101735386680763835789423207666416102355444464034512896 * r42_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r51_post
    have hs3 : B * S3 = S2 + N * k2.val := by
      dsimp [S3, S2]
      norm_num [B, N, N0, hcancel2] at hmac2 r33_post r43_post r52_post r61_post ⊢
      linear_combination
        hmac2 + 18446744073709551616 * r33_post +
        340282366920938463463374607431768211456 * r43_post +
        6277101735386680763835789423207666416102355444464034512896 * r52_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r61_post
    have hs4 : B * U = S3 + N * k3.val := by
      dsimp [U, S3]
      norm_num [B, N, N0, hcancel3] at hmac3 r44_post r53_post r62_post r71_post ⊢
      linear_combination
        hmac3 + 18446744073709551616 * r44_post +
        340282366920938463463374607431768211456 * r53_post +
        6277101735386680763835789423207666416102355444464034512896 * r62_post +
        115792089237316195423570985008687907853269984665640564039457584007913129639936 * r71_post
    have hmont : B^4 * U = T + N * q := by
      dsimp [q]
      linear_combination hs1 + B * hs2 + B^2 * hs3 + B^3 * hs4
  case hlt =>
    have hk := k.hBounds
    have hk1 := k1.hBounds
    have hk2 := k2.hBounds
    have hk3 := k3.hBounds
    have hq : q < B^4 := by
      dsimp [q]
      norm_num [B] at hk hk1 hk2 hk3 ⊢
      omega
    have hT : T < N * N := by
      simpa [T] using hinput
    have hU : U < 2 * N := by
      norm_num [B, N] at hmont hq hT ⊢
      omega
    simpa [U, limbs5Nat, Array.make] using hU
  all_goals
    constructor
    · exact out_post2
    · have hred :
          ((limbs4Nat out : ℕ) : F) =
            (U : F) := by
        rw [out_post1, cast_reduceOnce]
        congr 1
      have hz := congrArg (fun n : ℕ => (n : F)) hmont
      simp only [Nat.cast_mul, Nat.cast_add] at hz
      rw [hred]
      simpa [T, mul_comm] using hz

set_option maxHeartbeats 4000000 in
@[step]
theorem montgomery_reduce_spec (input : Array Std.U64 8#usize)
    (hinput : limbs8Nat input < N * N) :
    scalar.montgomery_reduce input ⦃ out =>
      limbs4Nat out < N ∧
      ((limbs4Nat out : ℕ) : F) *
          (((B^4 : ℕ) : F)) =
        ((limbs8Nat input : ℕ) : F) ⦄ := by
  unfold scalar.montgomery_reduce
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
    (ha : limbs4Nat a < N) :
    scalar.from_montgomery a ⦃ out =>
      limbs4Nat out < N ∧
      ((limbs4Nat out : ℕ) : F) * R =
        ((limbs4Nat a : ℕ) : F) ⦄ := by
  unfold scalar.from_montgomery
  step*
  all_goals
    subst i
    subst i1
    subst i2
    subst i3
  · have ha2 : limbs4Nat a < N * N := by
      have hP : 1 < N := by norm_num [N]
      nlinarith
    simpa [limbs8Nat, limbs4Nat, Array.make] using ha2
  · rw [← cast_B4_eq_R]
    simpa [limbs8Nat, limbs4Nat, Array.make] using
      And.intro out_post1 out_post2

set_option maxHeartbeats 4000000 in
@[step]
theorem mul_wide_spec (a b : Array Std.U64 4#usize) :
    scalar.mul_wide a b ⦃ out =>
      limbs8Nat out = limbs4Nat a * limbs4Nat b ⦄ := by
  unfold scalar.mul_wide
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
    (ha : limbs4Nat a < N)
    (hb : limbs4Nat b < N) :
    scalar.montgomery_mul a b ⦃ out =>
      limbs4Nat out < N ∧
      ((limbs4Nat out : ℕ) : F) *
          (((B^4 : ℕ) : F)) =
        ((limbs4Nat a * limbs4Nat b : ℕ) : F) ⦄ := by
  unfold scalar.montgomery_mul
  step*
  constructor
  · exact out_post1
  · rw [a1_post] at out_post2
    exact out_post2

/-- Multiplication by the generated R2 constant converts an ordinary
canonical residue into its canonical Montgomery representative. -/
theorem montgomery_mul_R2_spec (a : Array Std.U64 4#usize)
    (ha : limbs4Nat a < N) :
    scalar.montgomery_mul a scalar.R2 ⦃ out =>
      limbs4Nat out < N ∧
      ((limbs4Nat out : ℕ) : F) =
        ((limbs4Nat a : ℕ) : F) * R ⦄ := by
  apply WP.spec_mono
    (montgomery_mul_spec a scalar.R2 ha limbs4Nat_R2_lt_N)
  intro out hout
  rcases hout with ⟨hcanonical, hmont⟩
  constructor
  · exact hcanonical
  · apply R_isUnit.mul_right_cancel
    rw [cast_B4_eq_R] at hmont
    simp only [Nat.cast_mul, cast_limbs4Nat_R2_eq_R_sq] at hmont
    simpa only [mul_assoc] using hmont

/-- Encoding an ordinary canonical scalar into Montgomery form and immediately
decoding it returns the identical four limbs. -/
theorem montgomery_encode_decode_spec (a : Array Std.U64 4#usize)
    (ha : limbs4Nat a < N) :
    (do
      let encoded ← scalar.montgomery_mul a scalar.R2
      scalar.from_montgomery encoded) ⦃ out => out = a ⦄ := by
  apply WP.spec_bind (montgomery_mul_R2_spec a ha)
  intro encoded hencoded
  apply WP.spec_mono (from_montgomery_spec encoded hencoded.1)
  intro out hout
  have hz : ((limbs4Nat out : ℕ) : F) =
      ((limbs4Nat a : ℕ) : F) := by
    apply R_isUnit.mul_right_cancel
    exact hout.2.trans hencoded.2
  have hn : limbs4Nat out = limbs4Nat a := by
    have hv := congrArg ZMod.val hz
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hout.1,
      Nat.mod_eq_of_lt ha] using hv
  exact limbs4Nat_injective hn

#print axioms montgomery_cancel_mod
#print axioms montgomery_reduce_words_spec
#print axioms montgomery_encode_decode_spec

end Secp256r1ScalarSerialization.ScalarMontgomerySpec
