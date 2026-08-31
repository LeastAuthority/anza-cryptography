/-
# Primality and finite-field model for secp256r1

The secp256r1 base-field prime is

  p = 2^256 - 2^224 + 2^192 + 2^96 - 1
    = 115792089210356248762697446949407573530086143415290314195533631308867097853951.

Its primality proof is a seven-node Pratt certificate, with dependency tree

  p
  └─ 835945042244614951780389953367877943453916927241
     └─ 774023187263532362759620327192479577272145303
        ├─ 34282281433
        ├─ 11290956913871
        │  └─ 66417393611
        └─ 46076956964474543.

The factorizations used at these nodes are

  34282281433 - 1
    = 2^3 * 3 * 7 * 204061199,
  66417393611 - 1
    = 2 * 5 * 53 * 173 * 197 * 3677,
  11290956913871 - 1
    = 2 * 5 * 17 * 66417393611,
  46076956964474543 - 1
    = 2 * 23 * 18169 * 78283 * 704251,
  774023187263532362759620327192479577272145303 - 1
    = 2 * 3^2 * 2411 * 34282281433 * 11290956913871
        * 46076956964474543,
  835945042244614951780389953367877943453916927241 - 1
    = 2^3 * 3^3 * 5
        * 774023187263532362759620327192479577272145303,
  p - 1
    = 2 * 3 * 5^2 * 17 * 257 * 641 * 1531 * 65537 * 490463
        * 6700417
        * 835945042244614951780389953367877943453916927241.

Every remaining leaf prime is discharged by `norm_num`. Each certificate node
uses `lucas_primality`; the large modular powers are checked by kernel reduction
of the structurally recursive `powMod` below.
-/
import Mathlib

/-! ## Kernel-computable modular exponentiation -/

namespace Secp256r1Pratt

set_option maxRecDepth 8192

/-- Binary modular exponentiation, structurally recursive on `fuel` so that
the kernel can evaluate it by plain recursor reduction with GMP-fast `Nat`
operations at every step (well-founded recursion would not reduce).
Computes `a ^ e % n` whenever `e < 2 ^ fuel`. -/
def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, n => 1 % n
  | fuel + 1, a, e, n =>
    if e % 2 = 0 then
      if e = 0 then 1 % n else powMod fuel (a * a % n) (e / 2) n
    else
      powMod fuel (a * a % n) (e / 2) n * a % n

theorem powMod_eq (fuel : ℕ) :
    ∀ a e n : ℕ, e < 2 ^ fuel → powMod fuel a e n = a ^ e % n := by
  induction fuel with
  | zero =>
    intro a e n h
    have he : e = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using h)
    subst he
    simp [powMod]
  | succ fuel ih =>
    intro a e n h
    have h2 : e / 2 < 2 ^ fuel := by
      have hp : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
      omega
    rw [powMod]
    by_cases hp : e % 2 = 0
    · rw [if_pos hp]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg he, ih _ _ _ h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
        have hee : 2 * (e / 2) = e := by omega
        rw [hee]
    · rw [if_neg hp, ih _ _ _ h2, ← Nat.pow_mod, ← pow_two, ← pow_mul,
        Nat.mod_mul_mod, ← pow_succ]
      have hee : 2 * (e / 2) + 1 = e := by omega
      rw [hee]

theorem pow_mod_eq_of_powMod (fuel a e n r : ℕ) (hb : e < 2 ^ fuel)
    (h : powMod fuel a e n = r) : a ^ e % n = r :=
  (powMod_eq fuel a e n hb).symm.trans h

/-! ## Bridging `ℕ` congruences to `ZMod` power equations -/

theorem zmod_pow_eq (n w e r : ℕ) (h : w ^ e % n = r) :
    (w : ZMod n) ^ e = (r : ZMod n) := by
  calc (w : ZMod n) ^ e = ((w ^ e : ℕ) : ZMod n) := by rw [Nat.cast_pow]
    _ = ((w ^ e % n : ℕ) : ZMod n) := (ZMod.natCast_mod _ _).symm
    _ = (r : ZMod n) := by rw [h]

theorem zmod_pow_eq_one (n w e : ℕ) (h : w ^ e % n = 1) :
    (w : ZMod n) ^ e = 1 := by
  simpa using zmod_pow_eq n w e 1 h

theorem zmod_pow_ne_one (n w e r : ℕ) (hn : 1 < n) (hr : r ≠ 1)
    (h : w ^ e % n = r) : (w : ZMod n) ^ e ≠ 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hrn : r < n := h ▸ Nat.mod_lt _ (by omega)
  rw [zmod_pow_eq n w e r h]
  intro hc
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_cast_of_lt hrn, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at hv
  exact hr hv

/-! ## Pratt certificate nodes (bottom-up) -/

theorem prime_34282281433 : Nat.Prime 34282281433 := by
  have hb : (34282281433 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 34282281433 := by norm_num
  refine lucas_primality _ ((17 : ℕ) : ZMod 34282281433) ?_ ?_
  · refine zmod_pow_eq_one _ 17 _ (pow_mod_eq_of_powMod 256 17 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (34282281433 : ℕ) - 1 = 2 ^ 3 * (3 * (7 * (204061199))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)]
      refine zmod_pow_ne_one _ 17 _ 34282281432 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 17 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        refine zmod_pow_ne_one _ 17 _ 2081964342 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 17 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 17 _ 20356466339 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 17 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 17 _ 31815905754 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 17 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl

theorem prime_66417393611 : Nat.Prime 66417393611 := by
  have hb : (66417393611 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 66417393611 := by norm_num
  refine lucas_primality _ ((6 : ℕ) : ZMod 66417393611) ?_ ?_
  · refine zmod_pow_eq_one _ 6 _ (pow_mod_eq_of_powMod 256 6 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (66417393611 : ℕ) - 1 = 2 * (5 * (53 * (173 * (197 * (3677))))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
      refine zmod_pow_ne_one _ 6 _ 66417393610 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 6 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        refine zmod_pow_ne_one _ 6 _ 61126100703 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 6 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 6 _ 6582512042 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 6 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
            refine zmod_pow_ne_one _ 6 _ 31915108789 hn (by norm_num)
              (pow_mod_eq_of_powMod 256 6 _ _ _
                (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
            rfl
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
              refine zmod_pow_ne_one _ 6 _ 42189189063 hn (by norm_num)
                (pow_mod_eq_of_powMod 256 6 _ _ _
                  (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
              rfl
            · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
              refine zmod_pow_ne_one _ 6 _ 22248715490 hn (by norm_num)
                (pow_mod_eq_of_powMod 256 6 _ _ _
                  (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
              rfl

theorem prime_11290956913871 : Nat.Prime 11290956913871 := by
  have hb : (11290956913871 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 11290956913871 := by norm_num
  refine lucas_primality _ ((13 : ℕ) : ZMod 11290956913871) ?_ ?_
  · refine zmod_pow_eq_one _ 13 _ (pow_mod_eq_of_powMod 256 13 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (11290956913871 : ℕ) - 1 = 2 * (5 * (17 * (66417393611))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
      refine zmod_pow_ne_one _ 13 _ 11290956913870 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 13 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        refine zmod_pow_ne_one _ 13 _ 143627332910 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 13 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 13 _ 1388400962582 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 13 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rw [(Nat.prime_dvd_prime_iff_eq hq prime_66417393611).mp h]
          refine zmod_pow_ne_one _ 13 _ 4101875413716 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 13 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl

theorem prime_46076956964474543 : Nat.Prime 46076956964474543 := by
  have hb : (46076956964474543 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 46076956964474543 := by norm_num
  refine lucas_primality _ ((5 : ℕ) : ZMod 46076956964474543) ?_ ?_
  · refine zmod_pow_eq_one _ 5 _ (pow_mod_eq_of_powMod 256 5 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (46076956964474543 : ℕ) - 1 = 2 * (23 * (18169 * (78283 * (704251)))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
      refine zmod_pow_ne_one _ 5 _ 46076956964474542 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 5 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        refine zmod_pow_ne_one _ 5 _ 21157064686894433 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 5 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 5 _ 19827985741493455 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 5 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
            refine zmod_pow_ne_one _ 5 _ 42611498466014028 hn (by norm_num)
              (pow_mod_eq_of_powMod 256 5 _ _ _
                (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
            rfl
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
            refine zmod_pow_ne_one _ 5 _ 39823863406150289 hn (by norm_num)
              (pow_mod_eq_of_powMod 256 5 _ _ _
                (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
            rfl

theorem prime_774023187263532362759620327192479577272145303 : Nat.Prime 774023187263532362759620327192479577272145303 := by
  have hb : (774023187263532362759620327192479577272145303 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 774023187263532362759620327192479577272145303 := by norm_num
  refine lucas_primality _ ((3 : ℕ) : ZMod 774023187263532362759620327192479577272145303) ?_ ?_
  · refine zmod_pow_eq_one _ 3 _ (pow_mod_eq_of_powMod 256 3 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (774023187263532362759620327192479577272145303 : ℕ) - 1 = 2 * (3 ^ 2 * (2411 * (34282281433 * (11290956913871 * (46076956964474543))))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
      refine zmod_pow_ne_one _ 3 _ 774023187263532362759620327192479577272145302 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 3 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)]
        refine zmod_pow_ne_one _ 3 _ 342105087900156787254680645010758830420509371 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 3 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 3 _ 324584374317922097696394325333006843052436777 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 3 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq prime_34282281433).mp h]
            refine zmod_pow_ne_one _ 3 _ 595581219033769797539780519355039589707495215 hn (by norm_num)
              (pow_mod_eq_of_powMod 256 3 _ _ _
                (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
            rfl
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq prime_11290956913871).mp h]
              refine zmod_pow_ne_one _ 3 _ 204079885604637912806045183145727919649718033 hn (by norm_num)
                (pow_mod_eq_of_powMod 256 3 _ _ _
                  (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
              rfl
            · rw [(Nat.prime_dvd_prime_iff_eq hq prime_46076956964474543).mp h]
              refine zmod_pow_ne_one _ 3 _ 401626945418811252927162561870334717705066067 hn (by norm_num)
                (pow_mod_eq_of_powMod 256 3 _ _ _
                  (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
              rfl

theorem prime_835945042244614951780389953367877943453916927241 : Nat.Prime 835945042244614951780389953367877943453916927241 := by
  have hb : (835945042244614951780389953367877943453916927241 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 835945042244614951780389953367877943453916927241 := by norm_num
  refine lucas_primality _ ((11 : ℕ) : ZMod 835945042244614951780389953367877943453916927241) ?_ ?_
  · refine zmod_pow_eq_one _ 11 _ (pow_mod_eq_of_powMod 256 11 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (835945042244614951780389953367877943453916927241 : ℕ) - 1 = 2 ^ 3 * (3 ^ 3 * (5 * (774023187263532362759620327192479577272145303))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)]
      refine zmod_pow_ne_one _ 11 _ 835945042244614951780389953367877943453916927240 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 11 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)]
        refine zmod_pow_ne_one _ 11 _ 659583265388817893262429286824048416550690147508 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 11 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          refine zmod_pow_ne_one _ 11 _ 740637215997056829735642035568637448488372650221 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 11 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rw [(Nat.prime_dvd_prime_iff_eq hq prime_774023187263532362759620327192479577272145303).mp h]
          refine zmod_pow_ne_one _ 11 _ 131635143045193215265986545828163138097153446769 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 11 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl

theorem prime_115792089210356248762697446949407573530086143415290314195533631308867097853951 : Nat.Prime 115792089210356248762697446949407573530086143415290314195533631308867097853951 := by
  have hb : (115792089210356248762697446949407573530086143415290314195533631308867097853951 : ℕ) - 1 < 2 ^ 256 := by norm_num
  have hn : (1 : ℕ) < 115792089210356248762697446949407573530086143415290314195533631308867097853951 := by norm_num
  refine lucas_primality _ ((6 : ℕ) : ZMod 115792089210356248762697446949407573530086143415290314195533631308867097853951) ?_ ?_
  · refine zmod_pow_eq_one _ 6 _ (pow_mod_eq_of_powMod 256 6 _ _ 1 hb ?_)
    rfl
  · intro q hq hdvd
    have hfac : (115792089210356248762697446949407573530086143415290314195533631308867097853951 : ℕ) - 1 = 2 * (3 * (5 ^ 2 * (17 * (257 * (641 * (1531 * (65537 * (490463 * (6700417 * (835945042244614951780389953367877943453916927241)))))))))) := by norm_num
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
      refine zmod_pow_ne_one _ 6 _ 115792089210356248762697446949407573530086143415290314195533631308867097853950 hn (by norm_num)
        (pow_mod_eq_of_powMod 256 6 _ _ _
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
      rfl
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        refine zmod_pow_ne_one _ 6 _ 35023605962199012655950408426974944573707350271027821222272152018745053261006 hn (by norm_num)
          (pow_mod_eq_of_powMod 256 6 _ _ _
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
        rfl
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)]
          refine zmod_pow_ne_one _ 6 _ 6229376481089818046009298593172269900623949992504136305657492441987309054734 hn (by norm_num)
            (pow_mod_eq_of_powMod 256 6 _ _ _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
          rfl
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
            refine zmod_pow_ne_one _ 6 _ 2134607866216034886983661339381351782330682792970743088143795280383550005858 hn (by norm_num)
              (pow_mod_eq_of_powMod 256 6 _ _ _
                (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
            rfl
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
              refine zmod_pow_ne_one _ 6 _ 94784035371912852912874182022529621622294755194336741774199288822185853816770 hn (by norm_num)
                (pow_mod_eq_of_powMod 256 6 _ _ _
                  (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
              rfl
            · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
              · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                refine zmod_pow_ne_one _ 6 _ 73772617749849487604415205117597022814228633036826951038419219002741772834126 hn (by norm_num)
                  (pow_mod_eq_of_powMod 256 6 _ _ _
                    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                rfl
              · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                  refine zmod_pow_ne_one _ 6 _ 87083230532117752554147991845578870696698760857476716249127647529451443651015 hn (by norm_num)
                    (pow_mod_eq_of_powMod 256 6 _ _ _
                      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                  rfl
                · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                    refine zmod_pow_ne_one _ 6 _ 108225251348322012978461859646483553569711948028822648349432096442594643790199 hn (by norm_num)
                      (pow_mod_eq_of_powMod 256 6 _ _ _
                        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                    rfl
                  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                      refine zmod_pow_ne_one _ 6 _ 47551681459734928383308379463919739026341324778493777690629929511110838017908 hn (by norm_num)
                        (pow_mod_eq_of_powMod 256 6 _ _ _
                          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                      rfl
                    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                        refine zmod_pow_ne_one _ 6 _ 86900396401832178961235217232859237981114935325153096234781032859889316105536 hn (by norm_num)
                          (pow_mod_eq_of_powMod 256 6 _ _ _
                            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                        rfl
                      · rw [(Nat.prime_dvd_prime_iff_eq hq prime_835945042244614951780389953367877943453916927241).mp h]
                        refine zmod_pow_ne_one _ 6 _ 93882109679675135199221146535073045946130483842109404968837642110682298522059 hn (by norm_num)
                          (pow_mod_eq_of_powMod 256 6 _ _ _
                            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb) ?_)
                        rfl


end Secp256r1Pratt

theorem secp256r1_prime : Nat.Prime 115792089210356248762697446949407573530086143415290314195533631308867097853951 :=
  Secp256r1Pratt.prime_115792089210356248762697446949407573530086143415290314195533631308867097853951

instance fact_secp256r1_prime : Fact (Nat.Prime 115792089210356248762697446949407573530086143415290314195533631308867097853951) :=
  ⟨secp256r1_prime⟩

/-! ## The actual finite-field model -/

abbrev Secp256r1Field := ZMod 115792089210356248762697446949407573530086143415290314195533631308867097853951

example : Field Secp256r1Field := inferInstance
example : Fintype Secp256r1Field := inferInstance
example : Finite Secp256r1Field := inferInstance
example : Fintype.card Secp256r1Field = 115792089210356248762697446949407573530086143415290314195533631308867097853951 := by
  exact ZMod.card _

/-! ## Axiom audit -/

#print axioms secp256r1_prime
#print axioms fact_secp256r1_prime
#print axioms ZMod.instField
#print axioms ZMod.fintype
#print axioms Finite.of_fintype
