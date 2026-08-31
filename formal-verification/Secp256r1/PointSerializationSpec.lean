import Secp256r1.PointSerializationApi.Funs
import Secp256r1.CurveRepresentations
import Secp256r1.CurveFieldPrimitiveSpec
import Secp256r1.SquareSpec
import Secp256r1.CurveToAffineSpec
import Secp256r1.FieldSerializationSpec

/-!
# Uncompressed P-256 point serialization

This file connects the Aeneas evaluator for the original Rust point byte APIs
to canonical affine points.  Byte layout is stated independently below; it is
not defined by invoking the generated serializer.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.PointSerializationSpec

open CanonicalField CurveRepresentations

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Bytes32 := Array Std.U8 32#usize
abbrev Bytes64 := Array Std.U8 64#usize

/-- Reverse a fixed-width byte string, preserving its width by construction. -/
def reverse32 (bytes : Bytes32) : Bytes32 :=
  ⟨bytes.val.reverse, by simp⟩

/-- Concatenate two 32-byte coordinates into the Rust 64-byte wire layout. -/
def append32 (x y : Bytes32) : Bytes64 :=
  ⟨x.val ++ y.val, by simp⟩

/-- Coordinate byte order selected by the public Rust API. -/
def orient32 : Endianness → Bytes32 → Bytes32
  | .Big, bytes => bytes
  | .Little, bytes => reverse32 bytes

abbrev zeroBytes32 : Bytes32 := Array.repeat 32#usize 0#u8

@[simp]
theorem bytesNat_zeroBytes32 :
    FieldSerializationSpec.bytesNat zeroBytes32 = 0 := by
  decide

theorem orient32_eq_zeroBytes32_iff (e : Endianness) (bytes : Bytes32) :
    orient32 e bytes = zeroBytes32 ↔ bytes = zeroBytes32 := by
  cases e
  · rfl
  · constructor
    · intro h
      apply Subtype.ext
      have hval := congrArg (fun z : Bytes32 => z.val.reverse) h
      simpa [orient32, reverse32, zeroBytes32, Array.repeat] using hval
    · intro h
      subst bytes
      apply Subtype.ext
      simp [orient32, reverse32, zeroBytes32, Array.repeat]

@[simp]
theorem slice_zero_32_append32 (x y : Bytes32) :
    List.slice 0 32 (x.val ++ y.val) = x.val := by
  simp [List.slice]

@[simp]
theorem slice_32_64_append32 (x y : Bytes32) :
    List.slice 32 64 (x.val ++ y.val) = y.val := by
  simp [List.slice]

@[simp]
theorem slice_32_64_reverse_append32 (x y : Bytes32) :
    List.slice 32 64 (x.val.reverse ++ y.val.reverse) = y.val.reverse := by
  simpa [reverse32] using slice_32_64_append32 (reverse32 x) (reverse32 y)

theorem append32_oriented_eq_zero (e : Endianness) (x y : Bytes32)
    (h : append32 (orient32 e x) (orient32 e y) =
      Array.repeat 64#usize 0#u8) :
    x = zeroBytes32 ∧ y = zeroBytes32 := by
  have hxOriented : orient32 e x = zeroBytes32 := by
    apply Subtype.ext
    have hs := congrArg
      (fun z : Bytes64 => List.slice 0 32 z.val) h
    change List.slice 0 32
      ((orient32 e x).val ++ (orient32 e y).val) = _ at hs
    rw [slice_zero_32_append32] at hs
    simpa [zeroBytes32, Array.repeat, List.slice] using hs
  have hyOriented : orient32 e y = zeroBytes32 := by
    apply Subtype.ext
    have hs := congrArg
      (fun z : Bytes64 => List.slice 32 64 z.val) h
    change List.slice 32 64
      ((orient32 e x).val ++ (orient32 e y).val) = _ at hs
    rw [slice_32_64_append32] at hs
    simpa [zeroBytes32, Array.repeat, List.slice] using hs
  exact ⟨(orient32_eq_zeroBytes32_iff e x).mp hxOriented,
    (orient32_eq_zeroBytes32_iff e y).mp hyOriented⟩

theorem endianness_eq_little_run (e : Endianness) :
    Endianness.Insts.CoreCmpPartialEqEndianness.eq e Endianness.Little =
      ok (match e with | .Big => false | .Little => true) := by
  cases e <;>
    simp [Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant]

/-- The generated array equality used by the all-zero sentinel test has exactly
the structural equality semantics of a Rust byte array. -/
theorem byteArray_eq_spec {n : Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ flag => flag ↔ a = b ⦄ := by
  have heval :
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
          (Array.to_slice a) (Array.to_slice b) := by
    unfold core.array.equality.PartialEqArray.eq
      core.slice.cmp.PartialEqSlice.eq
    simp [Array.to_slice, Slice.length]
  rw [heval]
  apply WP.spec_mono
    (core.slice.cmp.PartialEqSlice.eq_homo_spec
      core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b) (by
        intro x y
        simp [liftFun2]))
  intro flag hflag
  have hslice : Array.to_slice a = Array.to_slice b ↔ a = b := by
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun s : Slice Std.U8 => s.val) h
    · intro h
      simpa [h]
  exact hflag.trans hslice

theorem result_eq_ok_of_spec_eq {α : Type} (m : Result α) (expected : α)
    (h : m ⦃ out => out = expected ⦄) : m = ok expected := by
  obtain ⟨out, hrun, hout⟩ := WP.spec_imp_exists h
  simpa [hout] using hrun

/-- Exact byte layout of the generated affine serializer, conditional only on
the already-proved exact field serializers for the two coordinates. -/
theorem affine_to_uncompressed_layout
    (raw : group.AffinePoint) (e : Endianness) (xBytes yBytes : Bytes32)
    (hfinite : raw.infinity = false)
    (hx : field.FieldElement.to_be_bytes raw.x = ok xBytes)
    (hy : field.FieldElement.to_be_bytes raw.y = ok yBytes) :
    group.AffinePoint.to_uncompressed raw e =
      ok (append32 (orient32 e xBytes) (orient32 e yBytes)) := by
  unfold group.AffinePoint.to_uncompressed group.AffinePoint.is_identity
  simp only [hfinite, Bool.false_eq_true, if_false, hx, hy, bind_tc_ok]
  cases e <;>
    simp [Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant, lift, Array.to_slice_mut,
      Array.to_slice, Array.from_slice, core.slice.Slice.reverse,
      Slice.length]
  all_goals apply result_eq_ok_of_spec_eq
  all_goals step <;> simp_all [orient32, reverse32, append32]
  all_goals step <;> simp_all [orient32, reverse32, append32]
  all_goals step <;> simp_all [orient32, reverse32, append32]
  all_goals step <;> simp_all [orient32, reverse32, append32]
  all_goals apply Subtype.ext
  all_goals rw [s3_post3]
  all_goals simp [List.setSlice!]
  all_goals rw [List.take_of_length_le (by simp)]
  all_goals rw [List.take_of_length_le (by simp)]

/-- The generated parser consumes exactly the layout emitted above.  The
coordinate decoders and curve check are kept as explicit hypotheses so this
lemma isolates the byte/slice implementation from the field and curve facts. -/
theorem affine_from_uncompressed_layout
    (e : Endianness) (xBytes yBytes : Bytes32)
    (x y : field.FieldElement) (raw : group.AffinePoint)
    (hnonzero :
      append32 (orient32 e xBytes) (orient32 e yBytes) ≠
        Array.repeat 64#usize 0#u8)
    (hx : field.FieldElement.from_be_bytes xBytes = ok (some x))
    (hy : field.FieldElement.from_be_bytes yBytes = ok (some y))
    (hnew : group.AffinePoint.new x y = ok (some raw)) :
    group.AffinePoint.from_uncompressed
        (append32 (orient32 e xBytes) (orient32 e yBytes)) e =
      ok (some raw) := by
  let wire := append32 (orient32 e xBytes) (orient32 e yBytes)
  let zeros := Array.repeat 64#usize 0#u8
  obtain ⟨flag, hflagRun, hflag⟩ := WP.spec_imp_exists
    (byteArray_eq_spec wire zeros)
  have hflagFalse : flag = false := Bool.eq_false_iff.mpr (fun htrue =>
    hnonzero (hflag.mp htrue))
  unfold group.AffinePoint.from_uncompressed
  change (do
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 wire zeros
    if b then ok (some group.AffinePoint.IDENTITY) else _) = _
  rw [hflagRun, hflagFalse]
  simp only [if_false, bind_tc_ok]
  cases e <;>
    simp [wire, zeros, Endianness.Insts.CoreCmpPartialEqEndianness.eq,
      Endianness.read_discriminant, orient32, reverse32, append32, lift,
      Array.to_slice_mut, Array.to_slice, Array.from_slice,
      core.slice.Slice.reverse, Slice.length, Slice.len,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      core.slice.Slice.copy_from_slice, hx, hy, hnew]

/-- The translated Rust curve-membership test accepts every finite canonical
affine representation. -/
theorem affine_is_on_curve_true (p : AffineRep)
    (hfinite : p.1.infinity = false) :
    group.AffinePoint.is_on_curve p.1 = ok true := by
  have heq := p.equation_of_not_infinity (by simp [hfinite])
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [P256Curve.W, zero_mul, zero_add, neg_mul, one_mul] at heq
  unfold group.AffinePoint.is_on_curve
  simp only [hfinite, Bool.false_eq_true, if_false]
  have hysq : field.FieldElement.square p.1.y = ok ((p.y * p.y).1) := by
    simpa only [AffineRep.y] using SquareRefinement.field_square_eq_rep p.y
  have hxsq : field.FieldElement.square p.1.x = ok ((p.x * p.x).1) := by
    simpa only [AffineRep.x] using SquareRefinement.field_square_eq_rep p.x
  rw [hysq, hxsq]
  simp only [bind_tc_ok]
  have hx3 :
      field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
        ((p.x * p.x).1) p.1.x = ok ((p.x * p.x * p.x).1) := by
    simpa only [AffineRep.x] using
      CurveFieldPrimitiveSpec.mul_exact (p.x * p.x) p.x
  have htriple : group.triple p.1.x = ok ((p.x + p.x + p.x).1) := by
    simpa only [AffineRep.x] using CurveFieldPrimitiveSpec.triple_exact p.x
  rw [hx3, htriple]
  simp only [bind_tc_ok]
  rw [CurveFieldPrimitiveSpec.sub_exact (p.x * p.x * p.x)
    (p.x + p.x + p.x)]
  rw [P256Curve.generated_curveB]
  simp only [bind_tc_ok]
  rw [show P256Curve.curveBRaw = P256Curve.curveBFromRust.1 from rfl]
  rw [CurveFieldPrimitiveSpec.add_exact
    (p.x * p.x * p.x - (p.x + p.x + p.x)) P256Curve.curveBFromRust]
  simp only [bind_tc_ok]
  rw [CurveFieldPrimitiveSpec.eq_exact]
  have heq' :
      p.y ^ 2 = p.x ^ 3 + -(3 * p.x) +
        CanonicalField.encodeRep (P256Curve.BNat : FieldQuotient.F) := by
    simpa only [add_zero, zero_add] using heq
  have hcoords :
      p.y * p.y =
        p.x * p.x * p.x - (p.x + p.x + p.x) + P256Curve.curveBFromRust := by
    rw [P256Curve.curveBFromRust_eq]
    calc
      p.y * p.y = p.y ^ 2 := by ring
      _ = p.x ^ 3 + -(3 * p.x) +
          CanonicalField.encodeRep (P256Curve.BNat : FieldQuotient.F) := heq'
      _ = p.x * p.x * p.x - (p.x + p.x + p.x) +
          CanonicalField.encodeRep (P256Curve.BNat : FieldQuotient.F) := by ring
  simp [hcoords]

/-- The field expression recomputed by the compressed parser is exactly the
square of the finite point's `y` coordinate. -/
theorem compressed_rhs_eq_y_square (p : AffineRep)
    (hfinite : p.1.infinity = false) :
    p.x * p.x * p.x - (p.x + p.x + p.x) + P256Curve.curveBFromRust =
      p.y * p.y := by
  have heq := p.equation_of_not_infinity (by simp [hfinite])
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [P256Curve.W, zero_mul, zero_add, neg_mul, one_mul] at heq
  rw [P256Curve.curveBFromRust_eq]
  have heq' :
      p.y ^ 2 = p.x ^ 3 + -(3 * p.x) +
        CanonicalField.encodeRep (P256Curve.BNat : FieldQuotient.F) := by
    simpa only [add_zero, zero_add] using heq
  calc
    p.x * p.x * p.x - (p.x + p.x + p.x) +
          CanonicalField.encodeRep (P256Curve.BNat : FieldQuotient.F) =
        p.y ^ 2 := by rw [heq']; ring
    _ = p.y * p.y := by ring

/-- Consequently the generated constructor returns the original finite
canonical point, not merely some extensionally equivalent point. -/
theorem affine_new_exact (p : AffineRep)
    (hfinite : p.1.infinity = false) :
    group.AffinePoint.new p.1.x p.1.y = ok (some p.1) := by
  unfold group.AffinePoint.new
  have hraw :
      ({ x := p.1.x, y := p.1.y, infinity := false } : group.AffinePoint) = p.1 := by
    cases p with
    | mk raw hraw =>
      cases raw with
      | mk x y infinity =>
        simp only at hfinite ⊢
        subst infinity
        rfl
  rw [hraw, affine_is_on_curve_true p hfinite]
  cases p with
  | mk raw hraw =>
    cases raw with
    | mk x y infinity =>
      simp only at hfinite ⊢
      subst infinity
      rfl

/-- Every canonical field representative has an exact generated 32-byte
encoding, and the generated parser returns the same raw representative.  The
natural value of those bytes is the canonical value of the decoded field
element. -/
theorem field_bytes_roundtrip (x : Rep) :
    ∃ bytes : Bytes32,
      field.FieldElement.to_be_bytes x.1 = ok bytes ∧
      field.FieldElement.from_be_bytes bytes = ok (some x.1) ∧
      FieldSerializationSpec.bytesNat bytes = (decodeRep x).val := by
  obtain ⟨bytes, hbytesRun, hbytesLt, hbytesValue⟩ := WP.spec_imp_exists
    (FieldSerializationSpec.verification_to_be_bytes_spec x)
  have hbytesRun' : field.FieldElement.to_be_bytes x.1 = ok bytes := by
    simpa only [field.verification_to_be_bytes] using hbytesRun
  have hbytesNat :
      FieldSerializationSpec.bytesNat bytes = (decodeRep x).val := by
    have hval := congrArg ZMod.val hbytesValue
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hbytesLt] using hval
  obtain ⟨parsed, hparsedRun, hreject, haccept⟩ := WP.spec_imp_exists
    (FieldSerializationSpec.verification_from_be_bytes_spec bytes)
  have hparsedRun' : field.FieldElement.from_be_bytes bytes = ok parsed := by
    simpa only [field.verification_from_be_bytes] using hparsedRun
  have hnotNone : parsed ≠ none := by
    intro hnone
    have hge := hreject.mp hnone
    exact (Nat.not_le_of_lt hbytesLt) hge
  cases parsed with
  | none => exact (hnotNone rfl).elim
  | some value =>
      obtain ⟨hcanonical, hdecode⟩ := haccept value rfl
      let parsedRep : Rep := ⟨value, hcanonical⟩
      have heq : parsedRep = x := by
        apply decodeRep_injective
        change FieldQuotient.decodeRaw value = decodeRep x
        rw [hdecode, hbytesValue]
      refine ⟨bytes, hbytesRun', ?_, hbytesNat⟩
      rw [hparsedRun']
      exact congrArg (fun z : Rep => ok (some z.1)) heq

theorem rep_eq_zero_of_encoded_bytes_zero (x : Rep) (bytes : Bytes32)
    (hbytesNat : FieldSerializationSpec.bytesNat bytes = (decodeRep x).val)
    (hzero : bytes = zeroBytes32) :
    x = 0 := by
  subst bytes
  have hval : (decodeRep x).val = 0 := by
    simpa using hbytesNat.symm
  apply decodeRep_injective
  simpa using ((ZMod.val_eq_zero (decodeRep x)).mp hval)

theorem finite_coordinates_not_both_zero (p : AffineRep)
    (hfinite : p.1.infinity = false) :
    ¬ (p.x = 0 ∧ p.y = 0) := by
  rintro ⟨hx, hy⟩
  have hrhs := compressed_rhs_eq_y_square p hfinite
  rw [hx, hy] at hrhs
  have hb : P256Curve.curveBFromRust = 0 := by simpa using hrhs
  have hbdecode := congrArg decodeRep hb
  rw [P256Curve.decode_curveBFromRust] at hbdecode
  have hbval : ((P256Curve.BNat : FieldQuotient.F).val) = 0 := by
    simpa using congrArg ZMod.val hbdecode
  have hbnat : P256Curve.BNat % FieldQuotient.P = 0 := by
    simpa only [ZMod.val_natCast] using hbval
  norm_num [P256Curve.BNat, FieldQuotient.P] at hbnat

theorem affine_uncompressed_wire_ne_zero (p : AffineRep)
    (hfinite : p.1.infinity = false) (e : Endianness)
    (xBytes yBytes : Bytes32)
    (hxNat : FieldSerializationSpec.bytesNat xBytes = (decodeRep p.x).val)
    (hyNat : FieldSerializationSpec.bytesNat yBytes = (decodeRep p.y).val) :
    append32 (orient32 e xBytes) (orient32 e yBytes) ≠
      Array.repeat 64#usize 0#u8 := by
  intro hzero
  obtain ⟨hxBytes, hyBytes⟩ := append32_oriented_eq_zero e xBytes yBytes hzero
  apply finite_coordinates_not_both_zero p hfinite
  exact ⟨rep_eq_zero_of_encoded_bytes_zero p.x xBytes hxNat hxBytes,
    rep_eq_zero_of_encoded_bytes_zero p.y yBytes hyNat hyBytes⟩

/-- End-to-end finite-point roundtrip through the actual generated
uncompressed serializer and parser, in either supported byte order. -/
theorem affine_uncompressed_roundtrip (p : AffineRep)
    (hfinite : p.1.infinity = false) (e : Endianness) :
    ∃ bytes : Bytes64,
      group.verification_affine_to_uncompressed p.1 e = ok bytes ∧
      group.verification_affine_from_uncompressed bytes e = ok (some p.1) := by
  obtain ⟨xBytes, hxTo, hxFrom, hxNat⟩ := field_bytes_roundtrip p.x
  obtain ⟨yBytes, hyTo, hyFrom, hyNat⟩ := field_bytes_roundtrip p.y
  let wire : Bytes64 := append32 (orient32 e xBytes) (orient32 e yBytes)
  have hto : group.AffinePoint.to_uncompressed p.1 e = ok wire := by
    simpa only [wire] using
      affine_to_uncompressed_layout p.1 e xBytes yBytes hfinite hxTo hyTo
  have hfrom : group.AffinePoint.from_uncompressed wire e = ok (some p.1) := by
    apply affine_from_uncompressed_layout e xBytes yBytes p.1.x p.1.y p.1
    · exact affine_uncompressed_wire_ne_zero p hfinite e xBytes yBytes hxNat hyNat
    · exact hxFrom
    · exact hyFrom
    · exact affine_new_exact p hfinite
  refine ⟨wire, ?_, ?_⟩
  · simpa only [group.verification_affine_to_uncompressed] using hto
  · simpa only [group.verification_affine_from_uncompressed] using hfrom

theorem generated_affine_identity_eq :
    group.AffinePoint.IDENTITY = AffineRep.identity.1 := by
  have h := AffineRep.verification_identity_exact
  simpa only [group.verification_affine_identity, Result.ok.injEq] using h

/-- The distinguished affine point has Rust's exact all-zero wire encoding in
both byte orders. -/
theorem affine_identity_to_uncompressed (e : Endianness) :
    group.verification_affine_to_uncompressed AffineRep.identity.1 e =
      ok (Array.repeat 64#usize 0#u8) := by
  unfold group.verification_affine_to_uncompressed
    group.AffinePoint.to_uncompressed group.AffinePoint.is_identity
  rfl

/-- The all-zero wire encoding is parsed as the exact canonical affine
identity in both byte orders. -/
theorem affine_identity_from_uncompressed (e : Endianness) :
    group.verification_affine_from_uncompressed
        (Array.repeat 64#usize 0#u8) e =
      ok (some AffineRep.identity.1) := by
  unfold group.verification_affine_from_uncompressed
    group.AffinePoint.from_uncompressed
  obtain ⟨flag, hrun, hsem⟩ := WP.spec_imp_exists
    (byteArray_eq_spec (Array.repeat 64#usize 0#u8)
      (Array.repeat 64#usize 0#u8))
  have htrue : flag = true := by
    simpa using hsem.mpr rfl
  simp only
  rw [hrun, htrue]
  simp [generated_affine_identity_eq]

/-- The distinguished point roundtrips through the actual generated
uncompressed evaluator in either supported byte order. -/
theorem affine_identity_uncompressed_roundtrip (e : Endianness) :
    ∃ bytes : Bytes64,
      group.verification_affine_to_uncompressed AffineRep.identity.1 e =
        ok bytes ∧
      group.verification_affine_from_uncompressed bytes e =
        ok (some AffineRep.identity.1) := by
  exact ⟨Array.repeat 64#usize 0#u8,
    affine_identity_to_uncompressed e,
    affine_identity_from_uncompressed e⟩

/-- Projective serialization first executes the proved Rust normalization and
then exactly the same generated affine serializer. -/
theorem projective_to_uncompressed_via_affine
    (p : ProjectiveRep) (e : Endianness) :
    group.verification_projective_to_uncompressed p.1 e =
      group.verification_affine_to_uncompressed
        (AffineRep.ofMathlib p.toAffine).1 e := by
  unfold group.verification_projective_to_uncompressed
    group.ProjectivePoint.to_uncompressed
    group.verification_affine_to_uncompressed
  rw [CurveToAffineSpec.projective_to_affine_exact p]
  simp only [bind_tc_ok]

#print axioms affine_to_uncompressed_layout
#print axioms affine_from_uncompressed_layout
#print axioms affine_is_on_curve_true
#print axioms affine_new_exact
#print axioms affine_uncompressed_roundtrip
#print axioms affine_identity_to_uncompressed
#print axioms affine_identity_from_uncompressed
#print axioms affine_identity_uncompressed_roundtrip
#print axioms projective_to_uncompressed_via_affine

end Secp256r1.PointSerializationSpec
