import Secp256r1.PointSerializationApi.CompressedFuns
import Secp256r1.PointSerializationSpec
import Secp256r1.FieldSqrtMath
import Secp256r1.FieldPowSpec

/-!
# Compressed P-256 point serialization

The evaluator definitions here are the Aeneas translation of the original
Rust compressed APIs.  Their byte layout is characterized independently; the
square-root loop and parity-selection proof follow below.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.CompressedPointSerializationSpec

open CanonicalField CurveRepresentations PointSerializationSpec

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Bytes33 := Array Std.U8 33#usize

/-- Prefix one byte to a 32-byte coordinate. -/
def prefixByte (tag : Std.U8) (bytes : Bytes32) : Bytes33 :=
  ⟨tag :: bytes.val, by simp⟩

@[simp] theorem take_all_bytes32 (bytes : Bytes32) :
    bytes.val.take 32 = bytes.val := by
  apply List.take_of_length_le
  simp

@[simp] theorem reverse_take_all_reverse_bytes32 (bytes : Bytes32) :
    (bytes.val.reverse.take 32).reverse = bytes.val := by
  rw [List.take_of_length_le (by simp)]
  simp

/-- SEC1 compressed prefix selected by the last big-endian byte of `y`. -/
def parityPrefix (yBytes : Bytes32) : Std.U8 :=
  if (yBytes.val[31] &&& 1#u8) = 1#u8 then 3#u8 else 2#u8

/-- Exact byte layout of the generated compressed serializer. -/
theorem affine_to_compressed_layout
    (raw : group.AffinePoint) (e : Endianness) (xBytes yBytes : Bytes32)
    (hfinite : raw.infinity = false)
    (hx : field.FieldElement.to_be_bytes raw.x = ok xBytes)
    (hy : field.FieldElement.to_be_bytes raw.y = ok yBytes) :
    group.AffinePoint.to_compressed raw e =
      ok (some (prefixByte (parityPrefix yBytes) (orient32 e xBytes))) := by
  unfold group.AffinePoint.to_compressed group.AffinePoint.is_identity
  simp only [hfinite, Bool.false_eq_true, if_false, hx, hy, bind_tc_ok]
  simp only [Array.index_usize, lift]
  cases e <;>
    simp [Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant, Array.to_slice_mut, Array.to_slice,
      Array.from_slice, core.slice.Slice.reverse, Slice.length]
  all_goals apply PointSerializationSpec.result_eq_ok_of_spec_eq
  all_goals by_cases hp : (yBytes.val[31] &&& 1#u8) = 1#u8
  all_goals simp only [hp, if_pos, Bool.false_eq_true, if_false, bind_tc_ok,
    parityPrefix]
  all_goals refine WP.spec_bind (Array.update_spec
    (Array.repeat 33#usize 0#u8) 0#usize _ (by norm_num)) ?_
  all_goals intro out1 hout1
  all_goals simp_all [orient32, reverse32, parityPrefix, prefixByte]
  all_goals step <;> simp_all [orient32, reverse32, parityPrefix, prefixByte]
  all_goals step <;> simp_all [orient32, reverse32, parityPrefix, prefixByte]
  all_goals apply Subtype.ext
  all_goals rw [s_post3]
  all_goals simp [List.setSlice!]
  all_goals rw [List.take_of_length_le (by simp)]

/-- The identity has no compressed 33-byte encoding, exactly as documented by
the Rust API. -/
theorem affine_identity_to_compressed (e : Endianness) :
    group.verification_affine_to_compressed AffineRep.identity.1 e = ok none := by
  unfold group.verification_affine_to_compressed
    group.AffinePoint.to_compressed group.AffinePoint.is_identity
  rfl

/-- Every non-SEC1 prefix is rejected before coordinate decoding, in either
byte order. -/
theorem affine_from_compressed_invalid_prefix (tag : Std.U8)
    (payload : Bytes32) (e : Endianness)
    (h2 : tag ≠ 2#u8) (h3 : tag ≠ 3#u8) :
    group.verification_affine_from_compressed (prefixByte tag payload) e =
      ok none := by
  unfold group.verification_affine_from_compressed
    group.AffinePoint.from_compressed
  have h2val : tag.val ≠ 2 := by
    intro h
    apply h2
    apply UScalar.eq_of_val_eq
    simpa using h
  have h3val : tag.val ≠ 3 := by
    intro h
    apply h3
    apply UScalar.eq_of_val_eq
    simpa using h
  simp [prefixByte, Array.index_usize, h2val, h3val]

def parityByte (bytes : Bytes32) : Std.U8 :=
  bytes.val[31] &&& 1#u8

theorem parityByte_val (bytes : Bytes32) :
    (parityByte bytes).val = FieldSerializationSpec.bytesNat bytes % 2 := by
  unfold parityByte
  rw [UScalar.val_and]
  change bytes.val[31].val &&& 1 = _
  rw [show 1 = 2 ^ 1 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod]
  norm_num
  exact (FieldSerializationSpec.bytesNat_mod_two bytes).symm

theorem parityByte_eq_iff (a b : Bytes32) :
    parityByte a = parityByte b ↔
      FieldSerializationSpec.bytesNat a % 2 =
        FieldSerializationSpec.bytesNat b % 2 := by
  constructor
  · intro h
    rw [← parityByte_val a, ← parityByte_val b, h]
  · intro h
    apply UScalar.eq_of_val_eq
    simpa only [parityByte_val] using h

theorem parityPrefix_and_one (bytes : Bytes32) :
    parityPrefix bytes &&& 1#u8 = parityByte bytes := by
  by_cases hodd : parityByte bytes = 1#u8
  · change (bytes.val[31] &&& 1#u8) = 1#u8 at hodd
    unfold parityPrefix parityByte
    rw [if_pos hodd]
    rw [hodd]
    decide
  · have hlt : (parityByte bytes).val < 2 := by
      rw [parityByte_val]
      exact Nat.mod_lt _ (by omega)
    have hne : (parityByte bytes).val ≠ 1 := by
      intro h
      apply hodd
      exact UScalar.eq_of_val_eq (by simpa using h)
    have hzero : parityByte bytes = 0#u8 := by
      apply UScalar.eq_of_val_eq
      norm_num
      omega
    change (bytes.val[31] &&& 1#u8) ≠ 1#u8 at hodd
    change (bytes.val[31] &&& 1#u8) = 0#u8 at hzero
    unfold parityPrefix parityByte
    rw [if_neg hodd]
    rw [hzero]
    decide

/-- The parity-selection tail shared by both generated prefix branches of the
compressed parser. -/
def selectCompressedRoot (tag : Std.U8) (x : field.FieldElement)
    (candidate : field.FieldElement) : Result (Option group.AffinePoint) := do
  let encoded ← field.FieldElement.to_be_bytes candidate
  let last ← Array.index_usize encoded 31#usize
  let candidateParity ← lift (last &&& 1#u8)
  let tagParity ← lift (tag &&& 1#u8)
  let selected ←
    if candidateParity != tagParity then
      field.FieldElement.Insts.CoreOpsArithNegFieldElement.neg candidate
    else ok candidate
  let selectedBytes ← field.FieldElement.to_be_bytes selected
  let selectedLast ← Array.index_usize selectedBytes 31#usize
  let selectedParity ← lift (selectedLast &&& 1#u8)
  let tagParity' ← lift (tag &&& 1#u8)
  if selectedParity = tagParity' then
    ok (some { x, y := selected, infinity := false })
  else ok none

theorem selectCompressedRoot_self (x : field.FieldElement) (y : Rep)
    (bytes : Bytes32)
    (hbytes : field.FieldElement.to_be_bytes y.1 = ok bytes) :
    selectCompressedRoot (parityPrefix bytes) x y.1 =
      ok (some { x, y := y.1, infinity := false }) := by
  have htag := parityPrefix_and_one bytes
  change parityPrefix bytes &&& 1#u8 = bytes.val[31] &&& 1#u8 at htag
  simp [selectCompressedRoot, hbytes, Array.index_usize, lift, htag]

theorem selectCompressedRoot_neg (x : field.FieldElement) (y : Rep)
    (yBytes negBytes : Bytes32) (hy : y ≠ 0)
    (hyBytes : field.FieldElement.to_be_bytes y.1 = ok yBytes)
    (hnegBytes : field.FieldElement.to_be_bytes (-y).1 = ok negBytes)
    (hyNat : FieldSerializationSpec.bytesNat yBytes = (decodeRep y).val)
    (hnegNat :
      FieldSerializationSpec.bytesNat negBytes = (decodeRep (-y)).val) :
    selectCompressedRoot (parityPrefix yBytes) x (-y).1 =
      ok (some { x, y := y.1, infinity := false }) := by
  have hyDecode : decodeRep y ≠ 0 := by
    intro hzero
    apply hy
    apply decodeRep_injective
    simpa using hzero
  have hmodNe :
      FieldSerializationSpec.bytesNat negBytes % 2 ≠
        FieldSerializationSpec.bytesNat yBytes % 2 := by
    rw [hnegNat, hyNat, decodeRep_neg]
    exact FieldSqrtMath.neg_val_mod_two_ne (decodeRep y) hyDecode
  have hparityNe : parityByte negBytes ≠ parityByte yBytes := by
    intro h
    exact hmodNe ((parityByte_eq_iff negBytes yBytes).mp h)
  have htag := parityPrefix_and_one yBytes
  change parityPrefix yBytes &&& 1#u8 = yBytes.val[31] &&& 1#u8 at htag
  change (negBytes.val[31] &&& 1#u8) ≠
    (yBytes.val[31] &&& 1#u8) at hparityNe
  have hlastModNe : negBytes.val[31].val % 2 ≠
      yBytes.val[31].val % 2 := by
    rw [← FieldSerializationSpec.bytesNat_mod_two negBytes,
      ← FieldSerializationSpec.bytesNat_mod_two yBytes]
    exact hmodNe
  simp [selectCompressedRoot, hnegBytes, Array.index_usize, lift, htag,
    hparityNe, hlastModNe, CurveFieldPrimitiveSpec.neg_exact, hyBytes]

/-- The generated selector maps either square root back to the unique root
whose canonical-value parity was carried by the wire prefix. -/
theorem selectCompressedRoot_of_candidate (x : field.FieldElement)
    (y candidate : Rep) (yBytes candidateBytes : Bytes32)
    (hyBytes : field.FieldElement.to_be_bytes y.1 = ok yBytes)
    (hcBytes :
      field.FieldElement.to_be_bytes candidate.1 = ok candidateBytes)
    (hyNat : FieldSerializationSpec.bytesNat yBytes = (decodeRep y).val)
    (hcNat :
      FieldSerializationSpec.bytesNat candidateBytes =
        (decodeRep candidate).val)
    (hroot : candidate = y ∨ candidate = -y) :
    selectCompressedRoot (parityPrefix yBytes) x candidate.1 =
      ok (some { x, y := y.1, infinity := false }) := by
  rcases hroot with hroot | hroot
  · subst candidate
    exact selectCompressedRoot_self x y yBytes hyBytes
  · by_cases hy : y = 0
    · have hc : candidate = y := by simpa [hy] using hroot
      rw [hc]
      exact selectCompressedRoot_self x y yBytes hyBytes
    · subst candidate
      exact selectCompressedRoot_neg x y yBytes candidateBytes hy hyBytes
        hcBytes hyNat hcNat

def evaluateCompressedRhs (x : field.FieldElement) :
    Result field.FieldElement := do
  let x2 ← field.FieldElement.square x
  let x3 ←
    field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul x2 x
  let threeX ← group.triple x
  let reduced ←
    field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub x3
      threeX
  let curveB ← group.CURVE_B
  field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add reduced
    curveB

theorem evaluateCompressedRhs_exact (p : AffineRep)
    (hfinite : p.1.infinity = false) :
    evaluateCompressedRhs p.1.x = ok ((p.y * p.y).1) := by
  unfold evaluateCompressedRhs
  have hx2 : field.FieldElement.square p.1.x = ok ((p.x * p.x).1) := by
    simpa only [AffineRep.x] using
      SquareRefinement.field_square_eq_rep p.x
  rw [hx2]
  simp only [bind_tc_ok]
  have hxraw : p.1.x = p.x.1 := rfl
  rw [hxraw]
  rw [CurveFieldPrimitiveSpec.mul_exact (p.x * p.x) p.x]
  rw [CurveFieldPrimitiveSpec.triple_exact p.x]
  simp only [bind_tc_ok]
  rw [CurveFieldPrimitiveSpec.sub_exact
    (p.x * p.x * p.x) (p.x + p.x + p.x)]
  rw [P256Curve.generated_curveB]
  simp only [bind_tc_ok]
  rw [show P256Curve.curveBRaw = P256Curve.curveBFromRust.1 from rfl]
  rw [CurveFieldPrimitiveSpec.add_exact
    (p.x * p.x * p.x - (p.x + p.x + p.x))
    P256Curve.curveBFromRust]
  exact congrArg (fun z : Rep => ok z.1)
    (PointSerializationSpec.compressed_rhs_eq_y_square p hfinite)

def finishCompressedPoint (tag : Std.U8) (x : field.FieldElement) :
    Result (Option group.AffinePoint) := do
  let rhs ← evaluateCompressedRhs x
  let root ← field.FieldElement.sqrt rhs
  match root with
  | none => ok none
  | some candidate => selectCompressedRoot tag x candidate

theorem finishCompressedPoint_exact (p : AffineRep)
    (hfinite : p.1.infinity = false)
    (yBytes candidateBytes : Bytes32)
    (hyBytes : field.FieldElement.to_be_bytes p.1.y = ok yBytes)
    (hcBytes : field.FieldElement.to_be_bytes
      (((p.y * p.y) ^ FieldSqrtMath.SqrtExponent).1) = ok candidateBytes)
    (hyNat : FieldSerializationSpec.bytesNat yBytes = (decodeRep p.y).val)
    (hcNat : FieldSerializationSpec.bytesNat candidateBytes =
      (decodeRep ((p.y * p.y) ^ FieldSqrtMath.SqrtExponent)).val) :
    finishCompressedPoint (parityPrefix yBytes) p.1.x = ok (some p.1) := by
  unfold finishCompressedPoint
  rw [evaluateCompressedRhs_exact p hfinite]
  simp only [bind_tc_ok]
  rw [FieldPowSpec.sqrt_square_exact p.y]
  simp only [bind_tc_ok]
  have hselect := selectCompressedRoot_of_candidate p.1.x p.y
    ((p.y * p.y) ^ FieldSqrtMath.SqrtExponent) yBytes candidateBytes
    hyBytes hcBytes hyNat hcNat
    (FieldPowSpec.sqrt_candidate_eq_or_eq_neg p.y)
  have hraw :
      ({ x := p.1.x, y := p.y.1, infinity := false } : group.AffinePoint) =
        p.1 := by
    cases p with
    | mk raw hraw =>
      cases raw with
      | mk x y infinity =>
        simp only at hfinite ⊢
        subst infinity
        rfl
  rw [hselect, hraw]

theorem parityPrefix_eq_two_or_three (bytes : Bytes32) :
    parityPrefix bytes = 2#u8 ∨ parityPrefix bytes = 3#u8 := by
  by_cases h : (bytes.val[31] &&& 1#u8) = 1#u8
  · right
    simp [parityPrefix, h]
  · left
    simp [parityPrefix, h]

/-- After decoding the `x` coordinate, the actual generated parser executes
the proved curve-RHS, square-root, and parity-selection evaluators. -/
theorem affine_from_compressed_layout (p : AffineRep)
    (hfinite : p.1.infinity = false) (e : Endianness)
    (xBytes yBytes candidateBytes : Bytes32)
    (hxBytes : field.FieldElement.from_be_bytes xBytes = ok (some p.1.x))
    (hyBytes : field.FieldElement.to_be_bytes p.1.y = ok yBytes)
    (hcBytes : field.FieldElement.to_be_bytes
      (((p.y * p.y) ^ FieldSqrtMath.SqrtExponent).1) = ok candidateBytes)
    (hyNat : FieldSerializationSpec.bytesNat yBytes = (decodeRep p.y).val)
    (hcNat : FieldSerializationSpec.bytesNat candidateBytes =
      (decodeRep ((p.y * p.y) ^ FieldSqrtMath.SqrtExponent)).val) :
    group.AffinePoint.from_compressed
        (prefixByte (parityPrefix yBytes) (orient32 e xBytes)) e =
      ok (some p.1) := by
  have hfinish := finishCompressedPoint_exact p hfinite yBytes candidateBytes
    hyBytes hcBytes hyNat hcNat
  rcases parityPrefix_eq_two_or_three yBytes with htag | htag
  · rw [htag] at hfinish ⊢
    cases e <;>
      simp [group.AffinePoint.from_compressed, prefixByte, orient32, reverse32,
        Endianness.Insts.CoreCmpPartialEqEndianness.eq,
        Endianness.read_discriminant, Array.index_usize, lift,
        Array.to_slice_mut, Array.to_slice, Array.from_slice,
        core.slice.Slice.reverse, Slice.length, Slice.len,
        core.slice.index.SliceIndexRangeUsizeSlice.index,
        core.slice.Slice.copy_from_slice, hxBytes]
    all_goals simpa [finishCompressedPoint, evaluateCompressedRhs,
      selectCompressedRoot, Array.index_usize, lift] using hfinish
  · rw [htag] at hfinish ⊢
    cases e <;>
      simp [group.AffinePoint.from_compressed, prefixByte, orient32, reverse32,
        Endianness.Insts.CoreCmpPartialEqEndianness.eq,
        Endianness.read_discriminant, Array.index_usize, lift,
        Array.to_slice_mut, Array.to_slice, Array.from_slice,
        core.slice.Slice.reverse, Slice.length, Slice.len,
        core.slice.index.SliceIndexRangeUsizeSlice.index,
        core.slice.Slice.copy_from_slice, hxBytes]
    all_goals simpa [finishCompressedPoint, evaluateCompressedRhs,
      selectCompressedRoot, Array.index_usize, lift] using hfinish

/-- End-to-end finite-point roundtrip through the actual generated compressed
serializer and parser, in either supported byte order. -/
theorem affine_compressed_roundtrip (p : AffineRep)
    (hfinite : p.1.infinity = false) (e : Endianness) :
    ∃ bytes : Bytes33,
      group.verification_affine_to_compressed p.1 e = ok (some bytes) ∧
      group.verification_affine_from_compressed bytes e = ok (some p.1) := by
  obtain ⟨xBytes, hxTo, hxFrom, hxNat⟩ :=
    PointSerializationSpec.field_bytes_roundtrip p.x
  obtain ⟨yBytes, hyTo, hyFrom, hyNat⟩ :=
    PointSerializationSpec.field_bytes_roundtrip p.y
  let candidate : Rep :=
    (p.y * p.y) ^ FieldSqrtMath.SqrtExponent
  obtain ⟨candidateBytes, hcTo, hcFrom, hcNat⟩ :=
    PointSerializationSpec.field_bytes_roundtrip candidate
  let wire : Bytes33 :=
    prefixByte (parityPrefix yBytes) (orient32 e xBytes)
  have hto : group.AffinePoint.to_compressed p.1 e = ok (some wire) := by
    simpa only [wire] using
      affine_to_compressed_layout p.1 e xBytes yBytes hfinite hxTo hyTo
  have hfrom : group.AffinePoint.from_compressed wire e = ok (some p.1) := by
    apply affine_from_compressed_layout p hfinite e xBytes yBytes
      candidateBytes hxFrom hyTo
    · simpa only [candidate] using hcTo
    · exact hyNat
    · simpa only [candidate] using hcNat
  refine ⟨wire, ?_, ?_⟩
  · simpa only [group.verification_affine_to_compressed] using hto
  · simpa only [group.verification_affine_from_compressed] using hfrom

#print axioms affine_to_compressed_layout
#print axioms affine_identity_to_compressed
#print axioms affine_from_compressed_invalid_prefix
#print axioms affine_from_compressed_layout
#print axioms affine_compressed_roundtrip


end Secp256r1.CompressedPointSerializationSpec
