import Secp256r1.FieldSerializationApi.Funs
import Secp256r1.InvertMontgomeryBoundary
import Secp256r1.BinaryGcdProof
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.BigOperators

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.FieldSerializationSpec

open FieldQuotient CanonicalField MulRefinement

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
    field.limbs_from_be_bytes bytes = ok (standardLimbs bytes) := by
  unfold field.limbs_from_be_bytes
  simp only [Array.index_usize]
  simp [standardLimbs, lift]

theorem be_bytes_from_limbs_run (limbs : Limbs) :
    field.be_bytes_from_limbs limbs = ok (standardBytes limbs) := by
  unfold field.be_bytes_from_limbs
  simp only [Array.index_usize]
  simp [standardBytes, lift]

theorem map_u8_bv_mk (l : List (BitVec UScalarTy.U8.numBits)) :
    List.map U8.bv (List.map UScalar.mk l) = l := by
  rw [List.map_map]
  simp only [UScalarTy.U8_numBits_eq, ↓U8.bv_UScalar_mk,
    List.map_id_fun, id_eq]

theorem u64_to_be_bytes_bv (x : Std.U64) :
    List.map U8.bv (core.num.U64.to_be_bytes x).val = x.bv.toBEBytes := by
  simp only [core.num.U64.to_be_bytes, map_u8_bv_mk]

theorem u64_from_be_bytes_to_be_bytes (x : Std.U64) :
    core.num.U64.from_be_bytes (core.num.U64.to_be_bytes x) = x := by
  rw [U64.eq_equiv_bv_eq]
  apply BitVec.toNat_injective
  simp only [core.num.U64.from_be_bytes, BitVec.toNat_cast]
  rw [u64_to_be_bytes_bv]
  simp only [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes]
  rw [List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (by norm_num)]
  simp only [BitVec.toNat_cast]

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

theorem limbs4Nat_injective : Function.Injective limbs4Nat := by
  intro a b h
  have hraw :
      rawNat ({ limbs := a } : RawFieldElement) =
        rawNat ({ limbs := b } : RawFieldElement) := by
    simpa only [MulRefinement.rawNat_eq_limbs4] using h
  have heq := CanonicalField.rawNat_injective hraw
  exact congrArg field.FieldElement.limbs heq

theorem bytesNat_injective : Function.Injective bytesNat := by
  intro a b h
  have hlimbs : standardLimbs a = standardLimbs b :=
    limbs4Nat_injective (by simpa [bytesNat] using h)
  calc
    a = standardBytes (standardLimbs a) :=
      (standardBytes_standardLimbs a).symm
    _ = standardBytes (standardLimbs b) := congrArg standardBytes hlimbs
    _ = b := standardBytes_standardLimbs b

theorem nat_eq_of_cast_eq {a b : ℕ} (ha : a < P) (hb : b < P)
    (h : (a : F) = (b : F)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

theorem binaryN_standardLimbs (bytes : Bytes) :
    BinaryGcdProof.N (standardLimbs bytes) = bytesNat bytes := by
  rw [← BinaryGcdProof.rawNat_eq_N, MulRefinement.rawNat_eq_limbs4]
  rfl

/-- Exact acceptance and rejection semantics of the translated parser. -/
theorem verification_from_be_bytes_spec (bytes : Bytes) :
    field.verification_from_be_bytes bytes ⦃ out =>
      (out = none ↔ P ≤ bytesNat bytes) ∧
      ∀ value, out = some value →
        IsCanonical value ∧ decodeRaw value = (bytesNat bytes : F) ⦄ := by
  unfold field.verification_from_be_bytes field.FieldElement.from_be_bytes
  rw [limbs_from_be_bytes_run]
  simp only [bind_tc_ok]
  unfold field.FieldElement.from_canonical_limbs
  step with BinaryGcdProof.ge_limbs_spec
  have hb : b = true ↔ P ≤ bytesNat bytes := by
    simpa only [BinaryGcdProof.N_modulus, binaryN_standardLimbs] using b_post
  split
  · constructor
    · constructor
      · intro _
        exact hb.mp (by simp_all)
      · intro _
        rfl
    · intro value hvalue
      simp at hvalue
  · have hlt : bytesNat bytes < P := by
      have : b ≠ true := by simp_all
      exact Nat.lt_of_not_ge (fun h => this (hb.mpr h))
    have hlt' : limbs4Nat (standardLimbs bytes) < P := by
      simpa [bytesNat] using hlt
    step with InvertMontgomeryBoundary.to_montgomery_spec (ha := hlt')
    constructor
    · simp [Nat.not_le.mpr hlt]
    · intro value hvalue
      simp only [Option.some.injEq] at hvalue
      subst value
      constructor
      · simpa [IsCanonical, MulRefinement.rawNat_eq_limbs4] using a_post1
      · simpa [bytesNat] using a_post2

/-- Exact value semantics of the translated serializer on canonical inputs. -/
theorem verification_to_be_bytes_spec (x : Rep) :
    field.verification_to_be_bytes x.1 ⦃ bytes =>
      bytesNat bytes < P ∧ (bytesNat bytes : F) = decodeRep x ⦄ := by
  have hx : limbs4Nat x.1.limbs < P := by
    rw [← MulRefinement.rawNat_eq_limbs4]
    exact x.2
  obtain ⟨a, hrun, ha, hvalue⟩ := WP.spec_imp_exists
    (InvertMontgomeryBoundary.from_montgomery_spec x.1.limbs hx)
  unfold field.verification_to_be_bytes field.FieldElement.to_be_bytes
  simp only [hrun, bind_tc_ok, be_bytes_from_limbs_run, WP.spec_ok]
  constructor
  · simpa [bytesNat_standardBytes] using ha
  · rw [bytesNat_standardBytes]
    change ((limbs4Nat a : ℕ) : F) = ((rawNat x.1 : ℕ) : F) * R⁻¹
    rw [MulRefinement.rawNat_eq_limbs4]
    exact hvalue

/-- Serializing a canonical representative and parsing the result returns the
same literal Rust representative. -/
theorem verification_to_be_bytes_exact (x : Rep) :
    ∃ bytes,
      field.verification_to_be_bytes x.1 = ok bytes ∧
      field.verification_from_be_bytes bytes = ok (some x.1) := by
  obtain ⟨bytes, hto, hlt, hdecode⟩ :=
    WP.spec_imp_exists (verification_to_be_bytes_spec x)
  obtain ⟨out, hfrom, hnone, haccepted⟩ :=
    WP.spec_imp_exists (verification_from_be_bytes_spec bytes)
  have houtNotNone : out ≠ none := by
    intro hout
    have hge := hnone.mp hout
    omega
  cases hout : out with
  | none => exact (houtNotNone hout).elim
  | some raw =>
      obtain ⟨hrawCanonical, hrawValue⟩ := haccepted raw hout
      let y : Rep := ⟨raw, hrawCanonical⟩
      have hy : y = x := by
        apply decodeRep_injective
        change decodeRaw raw = decodeRep x
        exact hrawValue.trans hdecode
      have hraw : raw = x.1 := congrArg Subtype.val hy
      refine ⟨bytes, hto, ?_⟩
      rw [hfrom, hout, hraw]

/-- Every successful canonical parse serializes back to the identical input
byte array.  The witness exposes the private Rust canonicality invariant. -/
theorem verification_from_be_bytes_exact (bytes : Bytes)
    (x : RawFieldElement)
    (hparse : field.verification_from_be_bytes bytes = ok (some x)) :
    ∃ hx : IsCanonical x,
      field.verification_to_be_bytes x = ok bytes := by
  obtain ⟨out, hout, hnone, haccepted⟩ :=
    WP.spec_imp_exists (verification_from_be_bytes_spec bytes)
  have houtEq : out = some x := by
    have : ok out = ok (some x) := hout.symm.trans hparse
    exact Result.ok.inj this
  obtain ⟨hx, hxValue⟩ := haccepted x houtEq
  let xr : Rep := ⟨x, hx⟩
  obtain ⟨encoded, hencoded, hencodedLt, hencodedValue⟩ :=
    WP.spec_imp_exists (verification_to_be_bytes_spec xr)
  have hbytesLt : bytesNat bytes < P := by
    apply Nat.lt_of_not_ge
    intro hge
    have : out = none := hnone.mpr hge
    rw [this] at houtEq
    simp at houtEq
  have hcast : (bytesNat encoded : F) = (bytesNat bytes : F) := by
    calc
      (bytesNat encoded : F) = decodeRep xr := hencodedValue
      _ = (bytesNat bytes : F) := hxValue
  have hnat : bytesNat encoded = bytesNat bytes :=
    nat_eq_of_cast_eq hencodedLt hbytesLt hcast
  have hbytes : encoded = bytes := bytesNat_injective hnat
  refine ⟨hx, ?_⟩
  exact hencoded.trans (congrArg ok hbytes)

theorem u64_from_be_bytes_mod_two
    (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    (core.num.U64.from_be_bytes
      (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val % 2 =
        b7.val % 2 := by
  have htest :
      (core.num.U64.from_be_bytes
        (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val.testBit 0 =
          b7.val.testBit 0 := by
    change
      (core.num.U64.from_be_bytes
        (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv.toNat.testBit 0 =
          b7.bv.toNat.testBit 0
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    rw [BitVec.getLsbD_eq_getElem (by norm_num),
        BitVec.getLsbD_eq_getElem (by norm_num)]
    simp only [core.num.U64.from_be_bytes, BitVec.getElem_cast,
      UScalar.bv_mk_apply,
      BitVec.fromBEBytes, BitVec.fromLEBytes_getElem, Array.make,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append,
      List.getElem_cons_zero, Nat.zero_div, Nat.zero_mod,
      Byte.testBit]
    rw [BitVec.getElem_eq_testBit_toNat]
  rcases Nat.mod_two_eq_zero_or_one
      (core.num.U64.from_be_bytes
        (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one b7.val with hb | hb
  · omega
  · have hnbit := (Nat.mod_two_eq_zero_iff_testBit_zero.mp hn)
    have hbbit := (Nat.mod_two_eq_one_iff_testBit_zero.mp hb)
    rw [htest] at hnbit
    simp_all
  · have hnbit := (Nat.mod_two_eq_one_iff_testBit_zero.mp hn)
    have hbbit := (Nat.mod_two_eq_zero_iff_testBit_zero.mp hb)
    rw [htest] at hnbit
    simp_all
  · omega

theorem standardLimbs_low_index (bytes : Bytes) :
    (standardLimbs bytes).val[0] =
      core.num.U64.from_be_bytes (Array.make 8#usize [
        bytes.val[24], bytes.val[25], bytes.val[26], bytes.val[27],
        bytes.val[28], bytes.val[29], bytes.val[30], bytes.val[31]]) := by
  rfl

theorem limbs4Nat_mod_two (a : Limbs) :
    limbs4Nat a % 2 = a.val[0].val % 2 := by
  have hfactor :
      limbs4Nat a = a.val[0].val + 2 *
        (2^63 * a.val[1].val + 2^127 * a.val[2].val +
          2^191 * a.val[3].val) := by
    unfold MulRefinement.limbs4Nat MulRefinement.B
    ring
  rw [hfactor, Nat.add_mod, Nat.mul_mod]
  norm_num

/-- A big-endian byte string's parity is carried by its last byte. -/
theorem bytesNat_mod_two (bytes : Bytes) :
    bytesNat bytes % 2 = bytes.val[31].val % 2 := by
  rw [bytesNat, limbs4Nat_mod_two, standardLimbs_low_index]
  exact u64_from_be_bytes_mod_two
    bytes.val[24] bytes.val[25] bytes.val[26] bytes.val[27]
    bytes.val[28] bytes.val[29] bytes.val[30] bytes.val[31]

#print axioms limbs_from_be_bytes_run
#print axioms be_bytes_from_limbs_run
#print axioms standardLimbs_standardBytes
#print axioms standardBytes_standardLimbs
#print axioms verification_from_be_bytes_spec
#print axioms verification_to_be_bytes_spec
#print axioms verification_to_be_bytes_exact
#print axioms verification_from_be_bytes_exact
#print axioms bytesNat_mod_two

end Secp256r1.FieldSerializationSpec
