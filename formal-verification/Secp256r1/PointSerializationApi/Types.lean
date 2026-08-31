-- THIS FILE CONTAINS THE INCREMENTAL AENEAS-GENERATED POINT-SERIALIZATION TYPES.
-- Types already emitted by the main verification extraction are imported.
import Secp256r1.VerificationApi.Types

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Secp256r1

/-- [solana_secp256r1::Endianness]
    Source: 'secp256r1/src/lib.rs', lines 32:0-35:1
    Visibility: public -/
@[discriminant isize]
inductive Endianness where
| Big : Endianness
| Little : Endianness

end Secp256r1
