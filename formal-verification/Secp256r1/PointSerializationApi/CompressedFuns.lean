-- THIS FILE CONTAINS THE INCREMENTAL AENEAS-GENERATED COMPRESSED-POINT DEFINITIONS.
-- Dependencies already emitted by the field, curve, and uncompressed APIs are imported.
import Secp256r1.PointSerializationApi.Funs

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Secp256r1

/-- [solana_secp256r1::field::P_PLUS_ONE_DIV_4] -/
@[global_simps, irreducible]
def field.P_PLUS_ONE_DIV_4 : Array Std.U8 32#usize :=
  Array.make 32#usize [
    63#u8, 255#u8, 255#u8, 255#u8, 192#u8, 0#u8, 0#u8, 0#u8, 64#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8
    ]

/-- [solana_secp256r1::field::FieldElement::pow]: inner loop body. -/
@[rust_loop_body]
def field.FieldElement.pow_loop0_loop0.body
  (self : field.FieldElement) (byte : Std.U8) (out : field.FieldElement)
  (bit : Std.Usize) :
  Result (ControlFlow (field.FieldElement × Std.Usize) field.FieldElement) := do
  if bit > 0#usize
  then
    let bit1 ← bit - 1#usize
    let out1 ← field.FieldElement.square out
    let i ← byte >>> bit1
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let out2 ←
        field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
          out1 self
      ok (cont (out2, bit1))
    else ok (cont (out1, bit1))
  else ok (done out)

/-- [solana_secp256r1::field::FieldElement::pow]: inner loop. -/
@[rust_loop]
def field.FieldElement.pow_loop0_loop0
  (self : field.FieldElement) (out : field.FieldElement) (byte : Std.U8)
  (bit : Std.Usize) : Result field.FieldElement := do
  loop
    (fun (out1, bit1) =>
      field.FieldElement.pow_loop0_loop0.body self byte out1 bit1)
    (out, bit)

/-- [solana_secp256r1::field::FieldElement::pow]: outer loop body. -/
@[rust_loop_body]
def field.FieldElement.pow_loop0.body
  (self : field.FieldElement) (exponent : Array Std.U8 32#usize)
  (out : field.FieldElement) (byte_index : Std.Usize) :
  Result (ControlFlow (field.FieldElement × Std.Usize) field.FieldElement) := do
  if byte_index < 32#usize
  then
    let byte ← Array.index_usize exponent byte_index
    let out1 ← field.FieldElement.pow_loop0_loop0 self out byte 8#usize
    let byte_index1 ← byte_index + 1#usize
    ok (cont (out1, byte_index1))
  else ok (done out)

/-- [solana_secp256r1::field::FieldElement::pow]: outer loop. -/
@[rust_loop]
def field.FieldElement.pow_loop0
  (self : field.FieldElement) (exponent : Array Std.U8 32#usize)
  (out : field.FieldElement) (byte_index : Std.Usize) :
  Result field.FieldElement := do
  loop
    (fun (out1, byte_index1) =>
      field.FieldElement.pow_loop0.body self exponent out1 byte_index1)
    (out, byte_index)

/-- [solana_secp256r1::field::FieldElement::pow] -/
@[reducible]
def field.FieldElement.pow
  (self : field.FieldElement) (exponent : Array Std.U8 32#usize) :
  Result field.FieldElement := do
  field.FieldElement.pow_loop0 self exponent field.FieldElement.ONE 0#usize

/-- [solana_secp256r1::field::FieldElement::sqrt] -/
def field.FieldElement.sqrt
  (self : field.FieldElement) : Result (Option field.FieldElement) := do
  let candidate ← field.FieldElement.pow self field.P_PLUS_ONE_DIV_4
  let fe ← field.FieldElement.square candidate
  let b ← field.FieldElement.Insts.CoreCmpPartialEqFieldElement.eq fe self
  if b
  then ok (some candidate)
  else ok none

/-- [solana_secp256r1::group::AffinePoint::from_compressed] -/
def group.AffinePoint.from_compressed
  (bytes : Array Std.U8 33#usize) (endianness : Endianness) :
  Result (Option group.AffinePoint) := do
  let i ← Array.index_usize bytes 0#usize
  if i != 2#u8
  then
    if i != 3#u8
    then ok none
    else
      let x_bytes := Array.repeat 32#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x_bytes)
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
          { start := 1#usize, «end» := 33#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let b ←
        Endianness.Insts.CoreCmpPartialEqEndianness.eq endianness Endianness.Little
      let x_bytes1 ←
        if b
        then
          do
          let x_bytes2 := to_slice_mut_back s2
          let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut x_bytes2)
          let s4 ← lift (core.slice.Slice.reverse s3)
          ok (to_slice_mut_back1 s4)
        else ok (to_slice_mut_back s2)
      let o ← field.FieldElement.from_be_bytes x_bytes1
      match o with
      | none => ok none
      | some x =>
        let fe ← field.FieldElement.square x
        let fe1 ←
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul fe x
        let fe2 ← group.triple x
        let fe3 ←
          field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub fe1 fe2
        let fe4 ← group.CURVE_B
        let rhs ←
          field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add fe3 fe4
        let o1 ← field.FieldElement.sqrt rhs
        match o1 with
        | none => ok none
        | some y =>
          let a ← field.FieldElement.to_be_bytes y
          let i1 ← Array.index_usize a 31#usize
          let i2 ← lift (i1 &&& 1#u8)
          let i3 ← lift (i &&& 1#u8)
          let y1 ←
            if i2 != i3
            then field.FieldElement.Insts.CoreOpsArithNegFieldElement.neg y
            else ok y
          let a1 ← field.FieldElement.to_be_bytes y1
          let i4 ← Array.index_usize a1 31#usize
          let i5 ← lift (i4 &&& 1#u8)
          let i6 ← lift (i &&& 1#u8)
          if i5 = i6
          then ok (some { x, y := y1, infinity := false })
          else ok none
  else
    let x_bytes := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x_bytes)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := 1#usize, «end» := 33#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b ←
      Endianness.Insts.CoreCmpPartialEqEndianness.eq endianness Endianness.Little
    let x_bytes1 ←
      if b
      then
        do
        let x_bytes2 := to_slice_mut_back s2
        let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut x_bytes2)
        let s4 ← lift (core.slice.Slice.reverse s3)
        ok (to_slice_mut_back1 s4)
      else ok (to_slice_mut_back s2)
    let o ← field.FieldElement.from_be_bytes x_bytes1
    match o with
    | none => ok none
    | some x =>
      let fe ← field.FieldElement.square x
      let fe1 ←
        field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul fe x
      let fe2 ← group.triple x
      let fe3 ←
        field.FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub fe1 fe2
      let fe4 ← group.CURVE_B
      let rhs ←
        field.FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add fe3 fe4
      let o1 ← field.FieldElement.sqrt rhs
      match o1 with
      | none => ok none
      | some y =>
        let a ← field.FieldElement.to_be_bytes y
        let i1 ← Array.index_usize a 31#usize
        let i2 ← lift (i1 &&& 1#u8)
        let i3 ← lift (i &&& 1#u8)
        let y1 ←
          if i2 != i3
          then field.FieldElement.Insts.CoreOpsArithNegFieldElement.neg y
          else ok y
        let a1 ← field.FieldElement.to_be_bytes y1
        let i4 ← Array.index_usize a1 31#usize
        let i5 ← lift (i4 &&& 1#u8)
        let i6 ← lift (i &&& 1#u8)
        if i5 = i6
        then ok (some { x, y := y1, infinity := false })
        else ok none

/-- [solana_secp256r1::group::AffinePoint::to_compressed] -/
def group.AffinePoint.to_compressed
  (self : group.AffinePoint) (endianness : Endianness) :
  Result (Option (Array Std.U8 33#usize)) := do
  let b ← group.AffinePoint.is_identity self
  if b
  then ok none
  else
    let x_bytes ← field.FieldElement.to_be_bytes self.x
    let y_bytes ← field.FieldElement.to_be_bytes self.y
    let i ← Array.index_usize y_bytes 31#usize
    let i1 ← lift (i &&& 1#u8)
    let prefix1 ← if i1 = 1#u8 then ok 3#u8 else ok 2#u8
    let b1 ←
      Endianness.Insts.CoreCmpPartialEqEndianness.eq endianness Endianness.Little
    let x_bytes1 ←
      if b1
      then
        do
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x_bytes)
        let s1 ← lift (core.slice.Slice.reverse s)
        ok (to_slice_mut_back s1)
      else ok x_bytes
    let out := Array.repeat 33#usize 0#u8
    let out1 ← Array.update out 0#usize prefix1
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
        { start := 1#usize, «end» := 33#usize }
    let s1 ← lift (Array.to_slice x_bytes1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out2 := index_mut_back s2
    ok (some out2)

/-- Stable extraction root for affine compressed serialization. -/
def group.verification_affine_to_compressed
  (point : group.AffinePoint) (endianness : Endianness) :
  Result (Option (Array Std.U8 33#usize)) := do
  group.AffinePoint.to_compressed point endianness

/-- Stable extraction root for affine compressed parsing. -/
def group.verification_affine_from_compressed
  (bytes : Array Std.U8 33#usize) (endianness : Endianness) :
  Result (Option group.AffinePoint) := do
  group.AffinePoint.from_compressed bytes endianness

end Secp256r1
