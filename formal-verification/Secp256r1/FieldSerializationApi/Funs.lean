-- THIS FILE CONTAINS THE INCREMENTAL AENEAS-GENERATED SERIALIZATION DEFINITIONS.
-- Unchanged dependencies are supplied by VerificationApi.Funs to avoid duplicate
-- declarations in the Secp256r1 namespace.
import Secp256r1.VerificationApi.Funs

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Secp256r1

/- The definitions below are copied verbatim from the dependency-closed Aeneas
output for the two verification roots, except for source-line comments. -/

def field.limbs_from_be_bytes
  (bytes : Array Std.U8 32#usize) : Result (Array Std.U64 4#usize) := do
  let i ← Array.index_usize bytes 24#usize
  let i1 ← Array.index_usize bytes 25#usize
  let i2 ← Array.index_usize bytes 26#usize
  let i3 ← Array.index_usize bytes 27#usize
  let i4 ← Array.index_usize bytes 28#usize
  let i5 ← Array.index_usize bytes 29#usize
  let i6 ← Array.index_usize bytes 30#usize
  let i7 ← Array.index_usize bytes 31#usize
  let limb0 ←
    lift (core.num.U64.from_be_bytes
      (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ]))
  let i8 ← Array.index_usize bytes 16#usize
  let i9 ← Array.index_usize bytes 17#usize
  let i10 ← Array.index_usize bytes 18#usize
  let i11 ← Array.index_usize bytes 19#usize
  let i12 ← Array.index_usize bytes 20#usize
  let i13 ← Array.index_usize bytes 21#usize
  let i14 ← Array.index_usize bytes 22#usize
  let i15 ← Array.index_usize bytes 23#usize
  let limb1 ←
    lift (core.num.U64.from_be_bytes
      (Array.make 8#usize [ i8, i9, i10, i11, i12, i13, i14, i15 ]))
  let i16 ← Array.index_usize bytes 8#usize
  let i17 ← Array.index_usize bytes 9#usize
  let i18 ← Array.index_usize bytes 10#usize
  let i19 ← Array.index_usize bytes 11#usize
  let i20 ← Array.index_usize bytes 12#usize
  let i21 ← Array.index_usize bytes 13#usize
  let i22 ← Array.index_usize bytes 14#usize
  let i23 ← Array.index_usize bytes 15#usize
  let limb2 ←
    lift (core.num.U64.from_be_bytes
      (Array.make 8#usize [ i16, i17, i18, i19, i20, i21, i22, i23 ]))
  let i24 ← Array.index_usize bytes 0#usize
  let i25 ← Array.index_usize bytes 1#usize
  let i26 ← Array.index_usize bytes 2#usize
  let i27 ← Array.index_usize bytes 3#usize
  let i28 ← Array.index_usize bytes 4#usize
  let i29 ← Array.index_usize bytes 5#usize
  let i30 ← Array.index_usize bytes 6#usize
  let i31 ← Array.index_usize bytes 7#usize
  let limb3 ←
    lift (core.num.U64.from_be_bytes
      (Array.make 8#usize [ i24, i25, i26, i27, i28, i29, i30, i31 ]))
  ok (Array.make 4#usize [ limb0, limb1, limb2, limb3 ])

def field.FieldElement.from_be_bytes
  (bytes : Array Std.U8 32#usize) : Result (Option field.FieldElement) := do
  let a ← field.limbs_from_be_bytes bytes
  field.FieldElement.from_canonical_limbs a

def field.be_bytes_from_limbs
  (limbs : Array Std.U64 4#usize) : Result (Array Std.U8 32#usize) := do
  let i ← Array.index_usize limbs 3#usize
  let limb3 ← lift (core.num.U64.to_be_bytes i)
  let i1 ← Array.index_usize limbs 2#usize
  let limb2 ← lift (core.num.U64.to_be_bytes i1)
  let i2 ← Array.index_usize limbs 1#usize
  let limb1 ← lift (core.num.U64.to_be_bytes i2)
  let i3 ← Array.index_usize limbs 0#usize
  let limb0 ← lift (core.num.U64.to_be_bytes i3)
  let i4 ← Array.index_usize limb3 0#usize
  let i5 ← Array.index_usize limb3 1#usize
  let i6 ← Array.index_usize limb3 2#usize
  let i7 ← Array.index_usize limb3 3#usize
  let i8 ← Array.index_usize limb3 4#usize
  let i9 ← Array.index_usize limb3 5#usize
  let i10 ← Array.index_usize limb3 6#usize
  let i11 ← Array.index_usize limb3 7#usize
  let i12 ← Array.index_usize limb2 0#usize
  let i13 ← Array.index_usize limb2 1#usize
  let i14 ← Array.index_usize limb2 2#usize
  let i15 ← Array.index_usize limb2 3#usize
  let i16 ← Array.index_usize limb2 4#usize
  let i17 ← Array.index_usize limb2 5#usize
  let i18 ← Array.index_usize limb2 6#usize
  let i19 ← Array.index_usize limb2 7#usize
  let i20 ← Array.index_usize limb1 0#usize
  let i21 ← Array.index_usize limb1 1#usize
  let i22 ← Array.index_usize limb1 2#usize
  let i23 ← Array.index_usize limb1 3#usize
  let i24 ← Array.index_usize limb1 4#usize
  let i25 ← Array.index_usize limb1 5#usize
  let i26 ← Array.index_usize limb1 6#usize
  let i27 ← Array.index_usize limb1 7#usize
  let i28 ← Array.index_usize limb0 0#usize
  let i29 ← Array.index_usize limb0 1#usize
  let i30 ← Array.index_usize limb0 2#usize
  let i31 ← Array.index_usize limb0 3#usize
  let i32 ← Array.index_usize limb0 4#usize
  let i33 ← Array.index_usize limb0 5#usize
  let i34 ← Array.index_usize limb0 6#usize
  let i35 ← Array.index_usize limb0 7#usize
  ok
    (Array.make 32#usize [
      i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
      i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31, i32, i33,
      i34, i35
      ])

def field.FieldElement.to_be_bytes
  (self : field.FieldElement) : Result (Array Std.U8 32#usize) := do
  let a ← field.from_montgomery self.limbs
  field.be_bytes_from_limbs a

def field.verification_from_be_bytes
  (bytes : Array Std.U8 32#usize) : Result (Option field.FieldElement) := do
  field.FieldElement.from_be_bytes bytes

def field.verification_to_be_bytes
  (value : field.FieldElement) : Result (Array Std.U8 32#usize) := do
  field.FieldElement.to_be_bytes value

end Secp256r1
