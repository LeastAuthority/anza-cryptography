import Secp256r1.ScalarSerializationApi.Funs
import Secp256r1.ScalarMontgomerySpec

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1ScalarSerialization.ScalarSerializationSpec

open ScalarMontgomerySpec

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Bytes := Array Std.U8 32#usize
abbrev Limbs := Array Std.U64 4#usize

/-- The four little-endian `u64` limbs denoted by a 32-byte big-endian string. -/
def standardLimbs (bytes : Bytes) : Limbs :=
  Array.make 4#usize [
    core.num.U64.from_be_bytes (Array.make 8#usize [
      bytes.val[24], bytes.val[25], bytes.val[26], bytes.val[27],
      bytes.val[28], bytes.val[29], bytes.val[30], bytes.val[31]]),
    core.num.U64.from_be_bytes (Array.make 8#usize [
      bytes.val[16], bytes.val[17], bytes.val[18], bytes.val[19],
      bytes.val[20], bytes.val[21], bytes.val[22], bytes.val[23]]),
    core.num.U64.from_be_bytes (Array.make 8#usize [
      bytes.val[8], bytes.val[9], bytes.val[10], bytes.val[11],
      bytes.val[12], bytes.val[13], bytes.val[14], bytes.val[15]]),
    core.num.U64.from_be_bytes (Array.make 8#usize [
      bytes.val[0], bytes.val[1], bytes.val[2], bytes.val[3],
      bytes.val[4], bytes.val[5], bytes.val[6], bytes.val[7]])]

/-- The ordinary unsigned big-endian integer represented by `bytes`. -/
def bytesNat (bytes : Bytes) : ℕ := limbs4Nat (standardLimbs bytes)

/-- The 32-byte big-endian encoding of four little-endian `u64` limbs. -/
def standardBytes (limbs : Limbs) : Bytes :=
  let limb3 := core.num.U64.to_be_bytes limbs.val[3]
  let limb2 := core.num.U64.to_be_bytes limbs.val[2]
  let limb1 := core.num.U64.to_be_bytes limbs.val[1]
  let limb0 := core.num.U64.to_be_bytes limbs.val[0]
  Array.make 32#usize [
    limb3.val[0], limb3.val[1], limb3.val[2], limb3.val[3],
    limb3.val[4], limb3.val[5], limb3.val[6], limb3.val[7],
    limb2.val[0], limb2.val[1], limb2.val[2], limb2.val[3],
    limb2.val[4], limb2.val[5], limb2.val[6], limb2.val[7],
    limb1.val[0], limb1.val[1], limb1.val[2], limb1.val[3],
    limb1.val[4], limb1.val[5], limb1.val[6], limb1.val[7],
    limb0.val[0], limb0.val[1], limb0.val[2], limb0.val[3],
    limb0.val[4], limb0.val[5], limb0.val[6], limb0.val[7]]

theorem limbs_from_be_bytes_run (bytes : Bytes) :
    scalar.limbs_from_be_bytes bytes = ok (standardLimbs bytes) := by
  unfold scalar.limbs_from_be_bytes
  simp only [Array.index_usize]
  simp [standardLimbs, lift]

theorem be_bytes_from_limbs_run (limbs : Limbs) :
    scalar.be_bytes_from_limbs limbs = ok (standardBytes limbs) := by
  unfold scalar.be_bytes_from_limbs
  simp only [Array.index_usize]
  simp [standardBytes, lift]

theorem map_u8_bv_mk (l : List (BitVec UScalarTy.U8.numBits)) :
    List.map U8.bv (List.map UScalar.mk l) = l := by
  rw [List.map_map]
  simp only [UScalarTy.U8_numBits_eq, ↓U8.bv_UScalar_mk,
    List.map_id_fun, id_eq]

theorem u64_from_be_bytes_to_be_bytes (x : Std.U64) :
    core.num.U64.from_be_bytes (core.num.U64.to_be_bytes x) = x := by
  rw [U64.eq_equiv_bv_eq]
  simp only [core.num.U64.from_be_bytes, core.num.U64.to_be_bytes,
    BitVec.fromBEBytes, BitVec.toBEBytes]
  have hm := map_u8_bv_mk x.bv.toLEBytes.reverse
  have hbytes :
      (List.map U8.bv
        (List.map (@UScalar.mk .U8) x.bv.toLEBytes.reverse)).reverse =
          x.bv.toLEBytes := by
    rw [hm, List.reverse_reverse]
  apply BitVec.ext
  intro i hi
  rw [← BitVec.getElem!_eq_getElem (hi := hi)]
  simp only [BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  rw [hbytes]
  rw [← BitVec.fromLEBytes_getElem! x.bv.toLEBytes i]
  rw [BitVec.fromLEBytes_toLEBytes (by norm_num)]
  simp only [BitVec.getElem!_cast]
  exact @BitVec.getElem!_eq_getElem _ x.bv i hi

@[simp] theorem array8_eta {α : Type} (a : Array α 8#usize) :
    Array.make 8#usize [a.val[0], a.val[1], a.val[2], a.val[3],
      a.val[4], a.val[5], a.val[6], a.val[7]] = a := by
  apply List.Vector.ext
  intro i
  fin_cases i <;> simp [Array.make, List.Vector.get]

theorem u64_from_expanded_to_be_bytes (x : Std.U64) :
    core.num.U64.from_be_bytes (Array.make 8#usize [
      (core.num.U64.to_be_bytes x).val[0],
      (core.num.U64.to_be_bytes x).val[1],
      (core.num.U64.to_be_bytes x).val[2],
      (core.num.U64.to_be_bytes x).val[3],
      (core.num.U64.to_be_bytes x).val[4],
      (core.num.U64.to_be_bytes x).val[5],
      (core.num.U64.to_be_bytes x).val[6],
      (core.num.U64.to_be_bytes x).val[7]]) = x := by
  rw [array8_eta, u64_from_be_bytes_to_be_bytes]

theorem standardLimbs_standardBytes (limbs : Limbs) :
    standardLimbs (standardBytes limbs) = limbs := by
  apply List.Vector.ext
  intro i
  fin_cases i
  · simpa [standardLimbs, standardBytes, Array.make, List.Vector.get] using
      u64_from_expanded_to_be_bytes limbs.val[0]
  · simpa [standardLimbs, standardBytes, Array.make, List.Vector.get] using
      u64_from_expanded_to_be_bytes limbs.val[1]
  · simpa [standardLimbs, standardBytes, Array.make, List.Vector.get] using
      u64_from_expanded_to_be_bytes limbs.val[2]
  · simpa [standardLimbs, standardBytes, Array.make, List.Vector.get] using
      u64_from_expanded_to_be_bytes limbs.val[3]

def uScalarEquivBitVec (ty : UScalarTy) :
    UScalar ty ≃ BitVec ty.numBits where
  toFun := UScalar.bv
  invFun := UScalar.mk
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

noncomputable local instance instFintypeBitVec (n : ℕ) :
    Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) BitVec.equivFin.toEquiv.symm

noncomputable local instance instFintypeU8 : Fintype Std.U8 :=
  Fintype.ofEquiv (BitVec 8) (uScalarEquivBitVec .U8).symm

noncomputable local instance instFintypeU64 : Fintype Std.U64 :=
  Fintype.ofEquiv (BitVec 64) (uScalarEquivBitVec .U64).symm

def arrayEquivVector {α : Type} (n : Usize) :
    Array α n ≃ List.Vector α n.val where
  toFun := fun x => ⟨x.val, x.property⟩
  invFun := fun x => ⟨x.val, x.property⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl

noncomputable local instance instFintypeArray {α : Type} [Fintype α]
    (n : Usize) : Fintype (Array α n) :=
  Fintype.ofEquiv (List.Vector α n.val) (arrayEquivVector n).symm

theorem card_u8 : Fintype.card Std.U8 = 2^8 := by
  calc
    Fintype.card Std.U8 = Fintype.card (BitVec 8) :=
      Fintype.card_congr (uScalarEquivBitVec .U8)
    _ = Fintype.card (Fin (2^8)) :=
      Fintype.card_congr BitVec.equivFin.toEquiv
    _ = 2^8 := Fintype.card_fin _

theorem card_u64 : Fintype.card Std.U64 = 2^64 := by
  calc
    Fintype.card Std.U64 = Fintype.card (BitVec 64) :=
      Fintype.card_congr (uScalarEquivBitVec .U64)
    _ = Fintype.card (Fin (2^64)) :=
      Fintype.card_congr BitVec.equivFin.toEquiv
    _ = 2^64 := Fintype.card_fin _

theorem u64_to_be_bytes_from_be_bytes (a : Array Std.U8 8#usize) :
    core.num.U64.to_be_bytes (core.num.U64.from_be_bytes a) = a := by
  apply Function.LeftInverse.rightInverse_of_card_le
    (f := core.num.U64.from_be_bytes) (g := core.num.U64.to_be_bytes)
  · exact u64_from_be_bytes_to_be_bytes
  · calc
      Fintype.card (Array Std.U8 8#usize) =
          Fintype.card (List.Vector Std.U8 8) :=
        Fintype.card_congr (arrayEquivVector 8#usize)
      _ = Fintype.card Std.U8 ^ 8 := card_vector 8
      _ ≤ Fintype.card Std.U64 := by rw [card_u8, card_u64]; norm_num

@[simp] theorem array32_eta {α : Type} (a : Array α 32#usize) :
    Array.make 32#usize [
      a.val[0], a.val[1], a.val[2], a.val[3],
      a.val[4], a.val[5], a.val[6], a.val[7],
      a.val[8], a.val[9], a.val[10], a.val[11],
      a.val[12], a.val[13], a.val[14], a.val[15],
      a.val[16], a.val[17], a.val[18], a.val[19],
      a.val[20], a.val[21], a.val[22], a.val[23],
      a.val[24], a.val[25], a.val[26], a.val[27],
      a.val[28], a.val[29], a.val[30], a.val[31]] = a := by
  apply List.Vector.ext
  intro i
  fin_cases i <;> simp [Array.make, List.Vector.get]

theorem standardBytes_standardLimbs (bytes : Bytes) :
    standardBytes (standardLimbs bytes) = bytes := by
  apply List.Vector.ext
  intro i
  fin_cases i <;>
    simp [standardLimbs, standardBytes, u64_to_be_bytes_from_be_bytes,
      Array.make, List.Vector.get]

theorem bytesNat_standardBytes (limbs : Limbs) :
    bytesNat (standardBytes limbs) = limbs4Nat limbs := by
  simp [bytesNat, standardLimbs_standardBytes]

abbrev B4 : ℕ := B ^ 4

@[step] theorem sub_limb_spec (a b borrow : Std.U64)
    (hborrow : borrow.val ≤ 1) :
    scalar.sub_limb a b borrow ⦃ difference borrow' =>
      difference.val + b.val + borrow.val = a.val + borrow'.val * B ∧
      borrow'.val ≤ 1 ⦄ := by
  unfold scalar.sub_limb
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

@[step] theorem sub_limbs_spec (a b : Limbs) :
    scalar.sub_limbs a b ⦃ out borrow =>
      limbs4Nat out + limbs4Nat b = limbs4Nat a + borrow.val * B4 ∧
      borrow.val ≤ 1 ⦄ := by
  unfold scalar.sub_limbs
  step*
  simp only [limbs4Nat, Array.make, List.getElem_cons_zero,
    List.getElem_cons_succ]
  simp_all only
  norm_num [B, B4] at *
  omega

@[step] theorem ge_limbs_spec (a b : Limbs) :
    scalar.ge_limbs a b ⦃ r =>
      (r = true ↔ limbs4Nat b ≤ limbs4Nat a) ⦄ := by
  unfold scalar.ge_limbs
  step as ⟨out, borrow, hsub, hborrow⟩
  simp only [decide_eq_true_iff, UScalar.eq_equiv]
  constructor
  · intro hb0
    rw [hb0] at hsub
    norm_num [B4] at hsub
    omega
  · intro hba
    have hout := limbs4Nat_lt_B4 out
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hborrow with hb0 | hb1
    · exact hb0
    · rw [hb1] at hsub
      norm_num [B4, B] at hsub hout ⊢
      omega

/-- The single conditional subtraction used by
`Scalar::from_bytes_reduced`.  One subtraction suffices because every input is
below `2^256`, while the P-256 scalar order is greater than `2^255`. -/
def canonicalReduce (limbs : Limbs) : Result Limbs := do
  let ge ← scalar.ge_limbs limbs scalar.MODULUS
  if ge then do
    let (out, _) ← scalar.sub_limbs limbs scalar.MODULUS
    ok out
  else
    ok limbs

theorem canonicalReduce_spec (limbs : Limbs) :
    canonicalReduce limbs ⦃ out =>
      limbs4Nat out = limbs4Nat limbs % N ∧ limbs4Nat out < N ⦄ := by
  unfold canonicalReduce
  step with ge_limbs_spec as ⟨ge, hge⟩
  have hinputB4 := limbs4Nat_lt_B4 limbs
  have hB4TwoN : B ^ 4 < 2 * N := by
    norm_num [B, N]
  have hinputTwoN : limbs4Nat limbs < 2 * N :=
    hinputB4.trans hB4TwoN
  have hgeN : ge = true ↔ N ≤ limbs4Nat limbs := by
    simpa only [limbs4Nat_modulus] using hge
  split
  · have hgeInput : N ≤ limbs4Nat limbs :=
      hgeN.mp (by simp_all)
    clear hge hgeN
    step as ⟨out, borrow, hsub, hborrow⟩
    rw [limbs4Nat_modulus] at hsub
    have houtB4 := limbs4Nat_lt_B4 out
    have hborrow0 : borrow.val = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hborrow with h0 | h1
      · exact h0
      · rw [h1] at hsub
        simp only [one_mul, B4] at hsub
        omega
    rw [hborrow0] at hsub
    simp only [zero_mul, Nat.add_zero] at hsub
    have hout : limbs4Nat out = limbs4Nat limbs - N :=
      Nat.eq_sub_of_add_eq hsub
    have hdiff : limbs4Nat limbs - N < N := by
      rw [Nat.sub_lt_iff_lt_add hgeInput]
      simpa only [two_mul] using hinputTwoN
    constructor
    · rw [hout, Nat.mod_eq_sub_mod hgeInput, Nat.mod_eq_of_lt]
      exact hdiff
    · rw [hout]
      exact hdiff
  · have hlt : limbs4Nat limbs < N := by
      apply Nat.lt_of_not_ge
      intro hgeInput
      have := hgeN.mpr hgeInput
      simp_all
    constructor
    · exact (Nat.mod_eq_of_lt hlt).symm
    · exact hlt

/-- Byte reversal, retaining the generated fixed-length array type. -/
def reverseBytes (bytes : Bytes) : Bytes :=
  ⟨bytes.val.reverse, by simp⟩

/-- The big-endian byte string consumed internally by either public parser
entry point. -/
def normalizedBytes (bytes : Bytes) : Endianness → Bytes
  | .Big => bytes
  | .Little => reverseBytes bytes

theorem reverse_slice_run (bytes : Bytes) :
    (do
      let (s, back) ← lift (Array.to_slice_mut bytes)
      let s1 ← lift (core.slice.Slice.reverse s)
      ok (back s1)) = ok (reverseBytes bytes) := by
  simp [lift, Array.to_slice_mut, Array.to_slice, core.slice.Slice.reverse,
    Array.from_slice, reverseBytes]

/-- Isolate the actual generated endian branch from scalar decoding. -/
theorem from_bytes_normalized_run (bytes : Bytes) (endianness : Endianness) :
    scalar.Scalar.from_bytes bytes endianness =
      (do
        let limbs ← scalar.limbs_from_be_bytes
          (normalizedBytes bytes endianness)
        scalar.Scalar.from_canonical_limbs limbs) := by
  cases endianness <;>
    simp [scalar.Scalar.from_bytes,
      Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant, normalizedBytes, reverse_slice_run]

theorem from_bytes_reduced_normalized_run
    (bytes : Bytes) (endianness : Endianness) :
    scalar.Scalar.from_bytes_reduced bytes endianness =
      (do
        let limbs ← scalar.limbs_from_be_bytes
          (normalizedBytes bytes endianness)
        let reduced ← canonicalReduce limbs
        let encoded ← scalar.montgomery_mul reduced scalar.R2
        ok { limbs := encoded }) := by
  cases endianness <;>
    simp [scalar.Scalar.from_bytes_reduced,
      Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant, normalizedBytes, reverse_slice_run,
      canonicalReduce]

theorem bytesNat_injective : Function.Injective bytesNat := by
  intro a b h
  have hlimbs : standardLimbs a = standardLimbs b :=
    limbs4Nat_injective (by simpa [bytesNat] using h)
  calc
    a = standardBytes (standardLimbs a) :=
      (standardBytes_standardLimbs a).symm
    _ = standardBytes (standardLimbs b) := congrArg standardBytes hlimbs
    _ = b := standardBytes_standardLimbs b

/-- Exact canonical acceptance/rejection and Montgomery semantics of the
actual generated `Scalar::from_bytes` evaluator, for either endian flag. -/
theorem verification_scalar_from_bytes_spec
    (bytes : Bytes) (endianness : Endianness) :
    scalar.verification_scalar_from_bytes bytes endianness ⦃ out =>
      (out = none ↔ N ≤ bytesNat (normalizedBytes bytes endianness)) ∧
      ∀ value, out = some value →
        limbs4Nat value.limbs < N ∧
        ((limbs4Nat value.limbs : ℕ) : F) =
          ((bytesNat (normalizedBytes bytes endianness) : ℕ) : F) * R ⦄ := by
  unfold scalar.verification_scalar_from_bytes
  rw [from_bytes_normalized_run, limbs_from_be_bytes_run]
  simp only [bind_tc_ok]
  unfold scalar.Scalar.from_canonical_limbs
  step with ge_limbs_spec
  have hb : b = true ↔
      N ≤ bytesNat (normalizedBytes bytes endianness) := by
    simpa only [limbs4Nat_modulus, bytesNat] using b_post
  split
  · constructor
    · constructor
      · intro _
        exact hb.mp (by simp_all)
      · intro _
        rfl
    · intro value hvalue
      simp at hvalue
  · have hlt : bytesNat (normalizedBytes bytes endianness) < N := by
      have : b ≠ true := by simp_all
      exact Nat.lt_of_not_ge (fun h => this (hb.mpr h))
    have hlimbs : limbs4Nat (standardLimbs
        (normalizedBytes bytes endianness)) < N := by
      simpa [bytesNat] using hlt
    apply WP.spec_bind (montgomery_mul_R2_spec _ hlimbs)
    intro a ha
    simp only [WP.spec_ok]
    constructor
    · constructor
      · intro hnone
        simp at hnone
      · intro hge
        omega
    · intro value hvalue
      simp only [Option.some.injEq] at hvalue
      subst value
      constructor
      · exact ha.1
      · simpa [bytesNat] using ha.2

/-- Exact reduced semantics of the actual generated
`Scalar::from_bytes_reduced` evaluator, for either endian flag.  In
particular, the generated conditional subtraction is enough to compute the
input integer modulo the scalar order. -/
theorem verification_scalar_from_bytes_reduced_spec
    (bytes : Bytes) (endianness : Endianness) :
    scalar.verification_scalar_from_bytes_reduced bytes endianness ⦃ value =>
      limbs4Nat value.limbs < N ∧
      ((limbs4Nat value.limbs : ℕ) : F) =
        ((bytesNat (normalizedBytes bytes endianness) % N : ℕ) : F) * R ⦄ := by
  unfold scalar.verification_scalar_from_bytes_reduced
  rw [from_bytes_reduced_normalized_run, limbs_from_be_bytes_run]
  simp only [bind_tc_ok]
  apply WP.spec_bind (canonicalReduce_spec
    (standardLimbs (normalizedBytes bytes endianness)))
  intro reduced hreduced
  apply WP.spec_bind (montgomery_mul_R2_spec reduced hreduced.2)
  intro encoded hencoded
  simp only [WP.spec_ok]
  constructor
  · exact hencoded.1
  · rw [hencoded.2, hreduced.1]
    rfl

/-- Exact semantic specification of the actual generated serializer on every
canonical Montgomery representation. -/
theorem verification_scalar_to_be_bytes_spec
    (value : scalar.Scalar) (hvalue : limbs4Nat value.limbs < N) :
    scalar.verification_scalar_to_be_bytes value ⦃ out =>
      bytesNat out < N ∧
      ((bytesNat out : ℕ) : F) * R =
        ((limbs4Nat value.limbs : ℕ) : F) ⦄ := by
  unfold scalar.verification_scalar_to_be_bytes scalar.Scalar.to_be_bytes
  step with from_montgomery_spec
  rw [be_bytes_from_limbs_run]
  simp only [WP.spec_ok]
  simpa [bytesNat_standardBytes] using And.intro a_post1 a_post2

/-- Reducing arbitrary input and then invoking the actual generated
serializer produces a canonical big-endian byte string whose integer is the
normalized input modulo the scalar order. -/
theorem verification_scalar_reduced_to_be_bytes
    (bytes : Bytes) (endianness : Endianness) :
    ∃ value outBytes,
      scalar.verification_scalar_from_bytes_reduced bytes endianness =
          ok value ∧
      scalar.verification_scalar_to_be_bytes value = ok outBytes ∧
      bytesNat outBytes =
        bytesNat (normalizedBytes bytes endianness) % N := by
  rcases WP.spec_imp_exists
      (verification_scalar_from_bytes_reduced_spec bytes endianness) with
    ⟨value, hvalueRun, hvalueCanonical, hvalueSemantics⟩
  rcases WP.spec_imp_exists
      (verification_scalar_to_be_bytes_spec value hvalueCanonical) with
    ⟨outBytes, houtRun, houtCanonical, houtSemantics⟩
  have hmodCanonical :
      bytesNat (normalizedBytes bytes endianness) % N < N :=
    Nat.mod_lt _ (by norm_num [N])
  have hcast : ((bytesNat outBytes : ℕ) : F) =
      ((bytesNat (normalizedBytes bytes endianness) % N : ℕ) : F) := by
    apply R_isUnit.mul_right_cancel
    exact houtSemantics.trans hvalueSemantics
  have hnat : bytesNat outBytes =
      bytesNat (normalizedBytes bytes endianness) % N := by
    have hv := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt houtCanonical,
      Nat.mod_eq_of_lt hmodCanonical] using hv
  exact ⟨value, outBytes, hvalueRun, houtRun, hnat⟩

theorem verification_scalar_reduced_to_be_bytes_big (bytes : Bytes) :
    ∃ value outBytes,
      scalar.verification_scalar_from_bytes_reduced bytes Endianness.Big =
          ok value ∧
      scalar.verification_scalar_to_be_bytes value = ok outBytes ∧
      bytesNat outBytes = bytesNat bytes % N := by
  simpa [normalizedBytes] using
    verification_scalar_reduced_to_be_bytes bytes Endianness.Big

theorem verification_scalar_reduced_to_be_bytes_little (bytes : Bytes) :
    ∃ value outBytes,
      scalar.verification_scalar_from_bytes_reduced bytes Endianness.Little =
          ok value ∧
      scalar.verification_scalar_to_be_bytes value = ok outBytes ∧
      bytesNat outBytes = bytesNat (reverseBytes bytes) % N := by
  simpa [normalizedBytes] using
    verification_scalar_reduced_to_be_bytes bytes Endianness.Little

/-- The opposite exact round trip: every canonical internal Montgomery
scalar survives the actual generated serializer and canonical big-endian
parser with identical raw limbs. -/
theorem verification_scalar_to_from_roundtrip_big
    (value : scalar.Scalar) (hvalue : limbs4Nat value.limbs < N) :
    ∃ bytes,
      scalar.verification_scalar_to_be_bytes value = ok bytes ∧
      scalar.verification_scalar_from_bytes bytes Endianness.Big =
        ok (some value) := by
  rcases WP.spec_imp_exists
      (verification_scalar_to_be_bytes_spec value hvalue) with
    ⟨bytes, hbytesRun, hbytesCanonical, hbytesSemantics⟩
  rcases WP.spec_imp_exists
      (verification_scalar_from_bytes_spec bytes Endianness.Big) with
    ⟨out, houtRun, houtReject, houtValues⟩
  cases out with
  | none =>
      have hge : N ≤ bytesNat bytes := by
        simpa [normalizedBytes] using houtReject.mp rfl
      omega
  | some parsed =>
      have hparsed := houtValues parsed rfl
      have hcast : ((limbs4Nat parsed.limbs : ℕ) : F) =
          ((limbs4Nat value.limbs : ℕ) : F) := by
        simpa [normalizedBytes] using hparsed.2.trans hbytesSemantics
      have hnat : limbs4Nat parsed.limbs = limbs4Nat value.limbs := by
        have hv := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hparsed.1,
          Nat.mod_eq_of_lt hvalue] using hv
      have hlimbs : parsed.limbs = value.limbs :=
        limbs4Nat_injective hnat
      have hscalar : parsed = value := by
        cases parsed
        cases value
        cases hlimbs
        rfl
      exact ⟨bytes, hbytesRun, hscalar ▸ houtRun⟩

/-- Parsing a canonical scalar and serializing it is an exact array-level
round trip.  For little-endian input the serializer's specified output is the
corresponding big-endian (reversed) byte string. -/
theorem verification_scalar_from_to_roundtrip
    (bytes : Bytes) (endianness : Endianness)
    (hcanonical : bytesNat (normalizedBytes bytes endianness) < N) :
    ∃ value,
      scalar.verification_scalar_from_bytes bytes endianness = ok (some value) ∧
      scalar.verification_scalar_to_be_bytes value =
        ok (normalizedBytes bytes endianness) := by
  rcases WP.spec_imp_exists
      (verification_scalar_from_bytes_spec bytes endianness) with
    ⟨out, hrun, hnone, hvalues⟩
  cases out with
  | none =>
      have hge : N ≤ bytesNat (normalizedBytes bytes endianness) :=
        hnone.mp rfl
      omega
  | some value =>
      have hvalue := hvalues value rfl
      rcases WP.spec_imp_exists
          (verification_scalar_to_be_bytes_spec value hvalue.1) with
        ⟨outBytes, houtRun, houtCanonical, houtSemantics⟩
      have hcast : ((bytesNat outBytes : ℕ) : F) =
          ((bytesNat (normalizedBytes bytes endianness) : ℕ) : F) := by
        apply R_isUnit.mul_right_cancel
        exact houtSemantics.trans hvalue.2
      have hnat : bytesNat outBytes =
          bytesNat (normalizedBytes bytes endianness) := by
        have hv := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt houtCanonical,
          Nat.mod_eq_of_lt hcanonical] using hv
      have hbytes : outBytes = normalizedBytes bytes endianness :=
        bytesNat_injective hnat
      exact ⟨value, hrun, hbytes ▸ houtRun⟩

theorem verification_scalar_from_to_roundtrip_big
    (bytes : Bytes) (hcanonical : bytesNat bytes < N) :
    ∃ value,
      scalar.verification_scalar_from_bytes bytes Endianness.Big =
        ok (some value) ∧
      scalar.verification_scalar_to_be_bytes value = ok bytes := by
  simpa [normalizedBytes] using
    verification_scalar_from_to_roundtrip bytes Endianness.Big hcanonical

theorem verification_scalar_from_to_roundtrip_little
    (bytes : Bytes) (hcanonical : bytesNat (reverseBytes bytes) < N) :
    ∃ value,
      scalar.verification_scalar_from_bytes bytes Endianness.Little =
        ok (some value) ∧
      scalar.verification_scalar_to_be_bytes value = ok (reverseBytes bytes) := by
  simpa [normalizedBytes] using
    verification_scalar_from_to_roundtrip bytes Endianness.Little hcanonical

#print axioms limbs_from_be_bytes_run
#print axioms standardBytes_standardLimbs
#print axioms canonicalReduce_spec
#print axioms verification_scalar_from_bytes_spec
#print axioms verification_scalar_from_bytes_reduced_spec
#print axioms verification_scalar_to_be_bytes_spec
#print axioms verification_scalar_reduced_to_be_bytes
#print axioms verification_scalar_reduced_to_be_bytes_big
#print axioms verification_scalar_reduced_to_be_bytes_little
#print axioms verification_scalar_to_from_roundtrip_big
#print axioms verification_scalar_from_to_roundtrip_big
#print axioms verification_scalar_from_to_roundtrip_little

end Secp256r1ScalarSerialization.ScalarSerializationSpec
