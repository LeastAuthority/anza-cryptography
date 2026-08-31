-- THIS FILE CONTAINS THE INCREMENTAL AENEAS-GENERATED POINT-SERIALIZATION DEFINITIONS.
-- Unchanged field and curve dependencies come from the existing generated APIs.
import Secp256r1.PointSerializationApi.Types
import Secp256r1.FieldSerializationApi.Funs

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Secp256r1

/-- [solana_secp256r1::{impl core::cmp::PartialEq<solana_secp256r1::Endianness> for solana_secp256r1::Endianness}::eq] -/
def Endianness.Insts.CoreCmpPartialEqEndianness.eq
  (self : Endianness) (other : Endianness) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [solana_secp256r1::group::{solana_secp256r1::group::AffinePoint}::new] -/
def group.AffinePoint.new
  (x : field.FieldElement) (y : field.FieldElement) :
  Result (Option group.AffinePoint) := do
  let b ← group.AffinePoint.is_on_curve { x, y, infinity := false }
  if b
  then ok (some { x, y, infinity := false })
  else ok none

/-- [solana_secp256r1::group::{solana_secp256r1::group::AffinePoint}::from_uncompressed] -/
def group.AffinePoint.from_uncompressed
  (bytes : Array Std.U8 64#usize) (endianness : Endianness) :
  Result (Option group.AffinePoint) := do
  let a := Array.repeat 64#usize 0#u8
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 bytes a
  if b
  then ok (some group.AffinePoint.IDENTITY)
  else
    let x_bytes := Array.repeat 32#usize 0#u8
    let y_bytes := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x_bytes)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := 0#usize, «end» := 32#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut y_bytes)
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := 32#usize, «end» := 64#usize }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let b1 ←
      Endianness.Insts.CoreCmpPartialEqEndianness.eq endianness Endianness.Little
    if b1
    then
      let x_bytes1 := to_slice_mut_back s2
      let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut x_bytes1)
      let s7 ← lift (core.slice.Slice.reverse s6)
      let y_bytes1 := to_slice_mut_back1 s5
      let (s8, to_slice_mut_back3) ← lift (Array.to_slice_mut y_bytes1)
      let s9 ← lift (core.slice.Slice.reverse s8)
      let x_bytes2 := to_slice_mut_back2 s7
      let o ← field.FieldElement.from_be_bytes x_bytes2
      match o with
      | none => ok none
      | some x =>
        let y_bytes2 := to_slice_mut_back3 s9
        let o1 ← field.FieldElement.from_be_bytes y_bytes2
        match o1 with
        | none => ok none
        | some y => group.AffinePoint.new x y
    else
      let x_bytes1 := to_slice_mut_back s2
      let o ← field.FieldElement.from_be_bytes x_bytes1
      match o with
      | none => ok none
      | some x =>
        let y_bytes1 := to_slice_mut_back1 s5
        let o1 ← field.FieldElement.from_be_bytes y_bytes1
        match o1 with
        | none => ok none
        | some y => group.AffinePoint.new x y

/-- [solana_secp256r1::group::{solana_secp256r1::group::AffinePoint}::is_identity] -/
def group.AffinePoint.is_identity
  (self : group.AffinePoint) : Result Bool := do
  ok self.infinity

/-- [solana_secp256r1::group::{solana_secp256r1::group::AffinePoint}::to_uncompressed] -/
def group.AffinePoint.to_uncompressed
  (self : group.AffinePoint) (endianness : Endianness) :
  Result (Array Std.U8 64#usize) := do
  let b ← group.AffinePoint.is_identity self
  if b
  then ok (Array.repeat 64#usize 0#u8)
  else
    let x_bytes ← field.FieldElement.to_be_bytes self.x
    let y_bytes ← field.FieldElement.to_be_bytes self.y
    let b1 ←
      Endianness.Insts.CoreCmpPartialEqEndianness.eq endianness Endianness.Little
    let (x_bytes1, y_bytes1) ←
      if b1
      then
        do
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x_bytes)
        let s1 ← lift (core.slice.Slice.reverse s)
        let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut y_bytes)
        let s3 ← lift (core.slice.Slice.reverse s2)
        let y_bytes2 := to_slice_mut_back1 s3
        let x_bytes2 := to_slice_mut_back s1
        ok (x_bytes2, y_bytes2)
      else ok (x_bytes, y_bytes)
    let out := Array.repeat 64#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := 0#usize, «end» := 32#usize }
    let s1 ← lift (Array.to_slice x_bytes1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    let (s3, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
        { start := 32#usize, «end» := 64#usize }
    let s4 ← lift (Array.to_slice y_bytes1)
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    ok (index_mut_back1 s5)

/-- [solana_secp256r1::group::{solana_secp256r1::group::ProjectivePoint}::to_uncompressed] -/
def group.ProjectivePoint.to_uncompressed
  (self : group.ProjectivePoint) (endianness : Endianness) :
  Result (Array Std.U8 64#usize) := do
  let ap ← group.ProjectivePoint.to_affine self
  group.AffinePoint.to_uncompressed ap endianness

/-- Stable extraction root for affine uncompressed serialization. -/
def group.verification_affine_to_uncompressed
  (point : group.AffinePoint) (endianness : Endianness) :
  Result (Array Std.U8 64#usize) := do
  group.AffinePoint.to_uncompressed point endianness

/-- Stable extraction root for affine uncompressed parsing. -/
def group.verification_affine_from_uncompressed
  (bytes : Array Std.U8 64#usize) (endianness : Endianness) :
  Result (Option group.AffinePoint) := do
  group.AffinePoint.from_uncompressed bytes endianness

/-- Stable extraction root for projective uncompressed serialization. -/
def group.verification_projective_to_uncompressed
  (point : group.ProjectivePoint) (endianness : Endianness) :
  Result (Array Std.U8 64#usize) := do
  group.ProjectivePoint.to_uncompressed point endianness

end Secp256r1
