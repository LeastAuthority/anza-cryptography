# secp256r1 field and curve: Rust → Charon → Aeneas → Lean

This directory contains a standalone, buildable translation and operational
refinement of the verification-relevant parts of `secp256r1/src/field.rs` and
the full projective addition/doubling formulas in `group.rs`. It gives an
explicit ring equivalence for the field and an explicit additive equivalence
for the curve-point group, together with evaluator-backed proofs of the
variable-base scalar-multiplication routine and the serialization paths
described below.

The concise, authoritative statement of covered source, established claims,
assumptions, and exclusions is in [PROOF_BOUNDARY.md](PROOF_BOUNDARY.md).

The proved result has two layers:

1. `CanonicalField.Rep` is the exact Aeneas-generated four-u64 representation
   restricted by the Rust invariant `rawNat x < p`.
2. `FieldOperationalEquiv.OperationalRep` wraps that subtype, but defines
   zero, one, addition, subtraction, multiplication, negation, and inverse by
   matching directly on the corresponding generated evaluators. Those
   operations satisfy the field laws and decoding is a genuine ring
   equivalence to Mathlib's prime field:

~~~lean
FieldOperationalEquiv.decodeRingEquiv :
  FieldOperationalEquiv.OperationalRep ≃+* ZMod P
~~~

Mathlib uses `RingEquiv` as the algebraic isomorphism between fields; because
both sides are fields, it also preserves inverse and division. The Rust source
does not implement `Div`: the operational results prove multiplication and
inversion separately, while the Lean `Div` instance is transported from the
mathematical field.

The underlying generated-operation refinement has no theorem hypotheses:

~~~lean
ImplementationProof.rustRefinesField :
  RustRefinesFieldTarget.RustRefinesField
~~~

Here

~~~text
p = 2^256 - 2^224 + 2^192 + 2^96 - 1
  = 115792089210356248762697446949407573530086143415290314195533631308867097853951.
~~~

## Concrete P-256 curve result

`P256Curve.W` is the concrete Mathlib `WeierstrassCurve` over the canonical
four-limb carrier `CanonicalField.Rep`, with coefficients

~~~text
(a1, a2, a3, a4, a6) = (0, 0, 0, -3, b)
b = 41058363725152142129326129780047268409114441015993725554835256314039467401291.
~~~

The proof establishes all of the following without theorem premises:

- mapping the Montgomery carrier through its proved ring equivalence gives the
  standard curve over `ZMod p` exactly;
- the discriminant decodes to the explicit nonzero residue
  `47064476442213300654454205837611899485069387829947879813735601543372794627813`,
  so both curves have Mathlib `IsElliptic` instances;
- the exact Aeneas-generated Montgomery arrays decode to standard P-256 `b`,
  `Gx`, and `Gy`;
- the standard generator satisfies the Weierstrass equation;
- canonical Rust affine encodings are equivalent to Mathlib affine points;
- canonical, on-curve Rust projective encodings, quotiented by the affine
  point they represent, carry an `AddCommGroup` whose addition is the quotient
  lift of the actual generated `group.verification_add` evaluator;
- that operational quotient is additively equivalent to Mathlib's standard
  affine and Jacobian P-256 point groups over `ZMod p`.

The structural carrier theorem is:

~~~lean
CurveImplementationProof.rustCurveCarrierIsMathlibP256 :
  W.map decodeRingEquiv.toRingHom = standardWF ∧
  W.IsElliptic ∧
  Nonempty (AffineRep ≃ W.toAffine.Point) ∧
  Nonempty (ProjectiveRep.SemanticQuotient ≃ W.toJacobian.Point)
~~~

The stronger operational results are:

~~~lean
CurveImplementationProof.generatedAddExact (p q : ProjectiveRep) :
  group.verification_add p.1 q.1 =
    ok (CurveImplementationProof.generatedAddSpec.repAdd p q).1

CurveImplementationProof.rustPointAddEquivStandardAffine :
  ProjectiveRep.SemanticQuotient ≃+ standardWF.toAffine.Point

CurveImplementationProof.rustPointAddEquivStandardJacobian :
  ProjectiveRep.SemanticQuotient ≃+ standardWF.toJacobian.Point
~~~

Here the source `Add` is definitionally the quotient lift of the generated
Rust evaluator; it is not an addition transported from Mathlib. The proof
unfolds the translated branch structure, proves exactness of the optimized
field square and every field primitive used by the formula, proves output
closure, and proves that the output denotes Mathlib addition. The translated
doubling entry point has an analogous unconditional execution and semantic
theorem, `generatedDoubleExact`.

Rust's projective identity is the sentinel `(0, 1, 0)`. It does not satisfy
Mathlib's homogeneous Jacobian equation (whose zero representative uses a
different coordinate class). `CurveRepresentations.lean` proves this fact and
branches on `z = 0`, mapping the sentinel to Mathlib zero before normalizing or
quotienting. It never inserts the sentinel itself as a Mathlib Jacobian point.

The representation assumptions are explicit subtype fields, not Lean axioms:
coordinates are canonical field representatives; affine infinity is the exact
private Rust sentinel; and a finite affine/nonzero-Jacobian value satisfies the
corresponding equation. The exact translated identity and generator inhabit
these subtypes, and translated full addition and doubling preserve the
projective invariant on such inputs.

## Variable-base scalar multiplication and bilinearity

The translated `ProjectivePoint::mul_scalar_vartime` entry point accepts an
arbitrary, unreduced `[u8; 32]`. `ScalarEncoding.scalarNat` decodes those bytes
as a big-endian natural number. The end-to-end theorem executes the actual
generated evaluator:

~~~lean
ScalarMulImplementationProof.generatedScalarMul_evaluator_exact
    (base : ProjectiveRep) (scalar : ScalarBytes) :
  group.verification_mul_scalar_vartime base.1 scalar =
    ok (ScalarMulImplementationProof.generatedScalarMulSpec.repMul
      base scalar).1
~~~

On the semantic projective quotient, the evaluator-induced operation is
exactly repeated operational addition:

~~~lean
generatedScalarMul scalar P = scalarNat scalar • P

generatedScalarMul scalar (P + Q) =
  generatedScalarMul scalar P + generatedScalarMul scalar Q
~~~

Scalar additivity and composition are also proved. Because the Rust input is
a fixed byte array rather than a scalar-field element, their unconditional
forms state the necessary no-wrap encoding premises explicitly:

~~~lean
scalarNat sum = scalarNat a + scalarNat b
scalarNat product = scalarNat a * scalarNat b
~~~

There are also modular versions over `ZMod N`. They require the explicit
group-exponent assumption `∀ P, N • P = 0`; under it, only equality of the
encoded scalars modulo `N` is required. Taking `N` to be the standard P-256
group order therefore remains conditional on a separate proof that this
integer annihilates the complete Mathlib P-256 point group. No curve-order
fact is silently assumed here.

The operational proof covers construction of the 16-entry table using the
generated full-add evaluator, the generated forward/reverse batch-normalize
loops and their single field inversion, generated mixed addition, both chains
of four generated doublings per byte, nibble indexing, and all 32 iterations
of the big-endian Horner loop.

## Field, scalar, and point serialization

The serialization results execute Aeneas translations of the corresponding
Rust evaluators. They are separate from the field and curve algebraic
isomorphisms: a correct codec does not by itself establish a field or group
law, and those laws do not by themselves establish a wire format.

### Field elements

For a 32-byte big-endian input, `FieldSerializationSpec.bytesNat` is its
ordinary unsigned integer. The translated field parser is proved to reject
exactly the inputs at least `p`; every accepted value is a canonical
Montgomery representative of that integer. The translated serializer has the
corresponding value semantics. Two literal array/representation roundtrips are
proved:

~~~lean
FieldSerializationSpec.verification_to_be_bytes_exact
FieldSerializationSpec.verification_from_be_bytes_exact
~~~

Thus serializing any `CanonicalField.Rep` and parsing it returns the identical
private Rust representation, while every successfully parsed byte string is
re-emitted byte-for-byte. These statements do not quantify over arbitrary raw
four-limb values that violate the private canonicality invariant.

### Scalars

The scalar codec is verified against the standard P-256 scalar order

~~~text
N = FFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551.
~~~

`ScalarMontgomerySpec.lean` proves the translated wide multiplication,
Montgomery reduction, encoding, and decoding facts needed at this boundary.
No primality assumption about `N` is used; cancellation needs only that the
Montgomery radix is a unit modulo the odd `N`.

For both endian flags, `ScalarSerializationSpec.lean` proves exact rejection
of noncanonical inputs by `Scalar::from_bytes`, Montgomery semantics for an
accepted input, and modulo-`N` semantics for `from_bytes_reduced`. It also
proves that one conditional subtraction is sufficient for every 256-bit input.
The Rust serializer always emits big-endian bytes, so the exact canonical
roundtrip is:

- big-endian input is returned unchanged;
- little-endian input is returned reversed, as its canonical big-endian form.

Conversely, serializing any internal scalar whose Montgomery limbs are below
`N` and parsing those big-endian bytes returns the identical raw limbs.

Reducing then serializing arbitrary input produces the big-endian encoding of
the normalized input integer modulo `N`. This scalar proof concerns the
`scalar.rs` `Scalar` codec. The verified variable-base point multiplication
accepts raw `[u8; 32]` directly and is specified separately by
`ScalarEncoding.scalarNat`.

### Curve points

For uncompressed affine points, the translated serializer is proved to emit
the two canonical 32-byte field coordinates, independently oriented according
to the requested endian flag. The translated parser is proved to consume that
layout when it is not the all-zero sentinel and its coordinate decoders and
on-curve constructor succeed. The
all-zero 64-byte Rust identity sentinel serializes and parses exactly in both
byte orders. For every well-formed `ProjectiveRep`, the translated projective
serializer first executes the proved `ProjectivePoint::to_affine` evaluator
and then the same affine serializer.

The proof also shows from the curve equation and nonzero `b` that a finite
point's emitted coordinates cannot equal the all-zero sentinel. Consequently
both finite points and the distinguished identity have end-to-end theorems:

~~~lean
PointSerializationSpec.affine_uncompressed_roundtrip
PointSerializationSpec.affine_identity_uncompressed_roundtrip
~~~

For compressed points, the stronger end-to-end finite-point theorem is
available:

~~~lean
CompressedPointSerializationSpec.affine_compressed_roundtrip
    (p : AffineRep) (hfinite : p.1.infinity = false) (e : Endianness) :
  ∃ bytes,
    group.verification_affine_to_compressed p.1 e = ok (some bytes) ∧
    group.verification_affine_from_compressed bytes e = ok (some p.1)
~~~

This proof executes the translated 256-bit, square-and-multiply field
exponentiation, proves that `(p + 1) / 4` produces one of the two roots of the
known square, and proves that the `02`/`03` prefix parity selects the original
canonical `y`. The identity intentionally has no compressed encoding and the
translated serializer returns `None`. The theorem covers bytes emitted from
well-formed finite points. Every prefix other than `02` or `03` is also proved
to be rejected before coordinate decoding. The proof does not yet characterize
all remaining malformed inputs, such as a noncanonical `x` or a nonsquare
curve right-hand side, nor package an all-input theorem saying that every
successful parse yields a unique `AffineRep`.

The endian flag affects coordinate bytes, not the SEC-style `02`/`03` prefix:
big endian uses canonical coordinate bytes directly, while little endian
reverses the coordinate bytes. Parity is taken from the low bit of canonical
big-endian `y`, matching the Rust implementation.

### Independent cvc5 checks

The files under `smt/` provide three small QF_BV regression checks: splitting
and recombining the 256-bit byte/limb layout, locating the parity bit in the
last big-endian byte, and showing that one subtraction of `N` suffices for a
256-bit scalar. Run them with:

~~~bash
cd formal-verification
scripts/check-serialization-smt.sh
~~~

All three queries must report `unsat`. cvc5 is an independent checker here;
its output or proof certificates are not imported into Lean. The Lean kernel
proofs of the translated evaluators remain authoritative, and cvc5 itself is
an additional trusted executable only when relying on these regression
checks.

## Exact scope and limitations

- The field arithmetic theorems quantify over canonical representatives, and
  the curve group-law theorems quantify over `ProjectiveRep`: the exact
  sentinel or a canonical, nonzero-`z`, on-curve triple. Serialization uses
  `Rep`, `AffineRep`, or `ProjectiveRep` as stated by each theorem. These
  results do not assert correctness on arbitrary raw Aeneas structures, nor do
  they prove that every public Rust construction path produces the subtypes.
- The projective quotient relation is equality of the represented affine
  Mathlib point. This is the appropriate Jacobian scaling quotient, but its
  equivalence to Rust's custom `ProjectivePoint::eq` implementation is not
  proved here.
- Quotient addition and variable-base scalar multiplication are
  evaluator-backed. The scalar proof also verifies the mixed-add and
  batch-normalization calls used internally. Quotient negation and subtraction
  remain transported after addition is fixed. Standalone `to_affine`, the
  finite affine `is_on_curve` path, and the serialization paths above are
  evaluator-backed by separate theorems. Rust projective negation/subtraction,
  point equality, fixed-base/double-scalar/multi-scalar multiplication, and
  arbitrary-input point-parser rejection remain outside the operational
  result.
- The scalar codec extraction intentionally uses a separate Lean namespace and
  generated `Scalar` type. No cross-namespace type equivalence to the main
  raw-byte point-scalar-multiplication API is asserted or needed by the current
  results.
- Curve points form an additive commutative group, not a ring, so their correct
  algebraic isomorphism is `AddEquiv` (`≃+`). The coordinate-field
  isomorphism is the `RingEquiv` (`≃+*`) above.
- `generator` is proved to be the standard named on-curve constant. Its order,
  the curve group order/cofactor, and a generating-property theorem are not
  proved here. Consequently the `ZMod` scalar-module results retain the
  annihilation assumption above. Timing, the intentional variable-time side
  channel, and memory safety are outside this functional-correctness proof.
- The trusted boundary includes the Lean kernel/Mathlib and fidelity of the
  Charon/Aeneas translation. The small source overlays are supplied as patch
  files; their intended semantic preservation is reviewed and tested, not
  proved inside Lean.

Primality.lean proves Nat.Prime p with an explicit Lucas/Pratt certificate.

## Why canonical representatives are necessary

The generated carrier exposes all four-limb values:

~~~lean
structure Secp256r1.field.FieldElement where
  limbs : Array Std.U64 4#usize
~~~

Rust's limb field is private, and the intended source invariant is that valid
values are represented below p. That privacy invariant is not encoded in the
generated Lean structure. The raw limb encoding of p is structurally distinct
from ZERO even though both decode to zero. Consequently, the unrestricted raw
structure cannot be the intended Mathlib field with structural equality.

FieldQuotient.lean gives a valid semantic alternative: quotient all raw values
by equality after Montgomery decoding. CanonicalField.lean gives the stronger
carrier used for operational verification: the subtype rawNat x < p. Packing
is injective on the exact generated type, so every ZMod p value has one
canonical Montgomery representative.

The field theorem's representation boundary is therefore the source-level
invariant that valid private `FieldElement` values are canonical. It is encoded
as the subtype `Rep`, rather than postulated as a Lean axiom, and closure is
proved for each verified operation. The nonzero premise on the `Some` branch of
inversion is the Rust `Option` contract: Mathlib's total inverse maps zero to
zero, whereas Rust returns `None`. The zero branch is proved separately.

## Operational proofs

The main proved equations are:

~~~lean
field.verification_add x.1 y.1 = ok ((x + y).1)
field.verification_sub x.1 y.1 = ok ((x - y).1)
field.verification_mul x.1 y.1 = ok ((x * y).1)
field.verification_neg x.1     = ok ((-x).1)
field.FieldElement.square x.1 = ok ((x * x).1)

field.verification_invert (0 : Rep).1 = ok none
x ≠ 0 → field.verification_invert x.1 = ok (some ((x⁻¹).1))
~~~

They are theorems about the generated functions. `OperationalRep` then fixes
its core operations to those evaluators and transfers the laws only after
these equalities are proved. The proofs cover:

- exact four-limb carry and borrow chains;
- conditional reduction after addition and subtraction;
- wide multiplication and Montgomery reduction;
- the optimized wide-square carry schedule and Montgomery reduction;
- the identity B^4 · out = input + p · q used by Montgomery reduction;
- canonical closure and decoder correctness;
- injectivity of canonical decoding, which upgrades decoder equality to
  literal representative equality.

InvertPrimitiveSpecs.lean also proves that the translated right shift divides
the represented natural by two and that the translated parity test is exact.
InvertMontgomeryBoundary.lean proves the public inversion boundary, and
BinaryGcdLoopBoundary.lean proves that the outer-loop contract implies the
original inverse contract. BinaryGcdProof.lean proves termination and
preservation of the binary-GCD invariants:

- the two inner-loop measures limbsNat u and limbsNat v;
- the outer-loop measure limbsNat u + limbsNat v;
- positivity/coprimality;
- u = value · x1 and v = value · x2 modulo p;
- x1,x2 < p.

It then discharges InvertRepObligation.BinaryGcdObligation, which closes the
nonzero inversion proof used by ImplementationProof.rustRefinesField.

## Verification overlay patches

From the `cryptography` repository root, apply the five verification overlays
in this order:

~~~bash
git apply formal-verification/field-aeneas.patch
git apply formal-verification/curve-aeneas.patch
git apply formal-verification/field-serialization-aeneas.patch
git apply formal-verification/scalar-bytes-aeneas.patch
git apply formal-verification/point-serialization-aeneas.patch
cargo test --locked --lib -p solana-secp256r1
~~~

The combined patch stack passes all 30 `solana-secp256r1` library tests.
These files are verification overlays, not proposed production changes.

`field-aeneas.patch` makes two small source changes:

- the fixed four-step add_limbs and sub_limbs loops are written as four calls
  to add_limb/sub_limb helpers; this exposes the carry chain to Aeneas without
  changing the calculation;
- nine public verification_* wrappers provide stable Charon extraction roots,
  including verification_invert.

The helpers use Boolean || instead of Boolean bitwise |. Both Boolean operands
have already been evaluated into local variables, so this preserves the value
and evaluation behavior relevant here while avoiding an unsupported Aeneas
Boolean bitwise operation.

`curve-aeneas.patch` adds ten forwarding functions as stable Charon roots for
the original affine identity/generator/curve test and projective
identity/generator/conversion/doubling/addition/mixed-addition/scalar-
multiplication functions. Charon does not accept inherent-implementation
methods directly as `--start-from` roots. To avoid unsupported iterator models,
the patch also mechanically rewrites the scalar table/byte loops and both
batch-normalization iterator loops as indexed `while` loops. The arithmetic,
index order, and branch bodies are unchanged. This source-level control-flow
equivalence is reviewed and covered by the original tests, but is part of the
translation-fidelity boundary rather than a theorem proved in Lean.

`field-serialization-aeneas.patch` adds field parser/serializer extraction
roots and expands the fixed 32-byte/four-limb iterator code into explicit
indexing. `scalar-bytes-aeneas.patch` adds scalar codec roots, replaces two
fixed-array copies by direct array copies, and expands the fixed byte/limb and
borrow loops. `point-serialization-aeneas.patch` adds the five point-codec
roots; it rewrites `then_some`/`?` sugar as explicit branches and rewrites the
fixed field-power loops as indexed `while` loops. These changes preserve the
branch results, byte order, and iteration order relevant to the proof, but
their source-level equivalence and Charon/Aeneas translation fidelity remain
explicit trusted-boundary assumptions.

## Reproduce the translation

Versions used:

- Charon 0.1.212 (`9dd7f23`) with Rust nightly-2026-06-01;
- Aeneas translator ce1708e;
- Aeneas Lean support library 3b85a8f;
- Lean 4.30.0-rc2;
- cvc5 1.3.4 for the optional SMT regression checks.

Prerequisites are Git, GNU Make, rustup, OCaml 5 with opam, elan, and the
standard `cmp` and GNU `patch` utilities. cvc5 is optional. The pinned Aeneas
revision uses the following OCaml setup (skip this if those packages are
already installed in an active OCaml 5 switch):

~~~bash
opam switch create 5.3.0
eval "$(opam env --switch=5.3.0)"
opam install ppx_deriving visitors easy_logging zarith yojson core_unix odoc \
  ocamlgraph menhir ocamlformat.0.27.0 unionFind progress domainslib
~~~

The checked-in `lean-toolchain` lets elan install the pinned Lean release when
`lake` is first invoked.

The Lake project fetches the committed Aeneas Lean support library and Mathlib
revisions automatically. To reproduce the Rust-to-Lean translation itself,
build the pinned Aeneas translator; its `make setup-charon` target checks out
the matching Charon commit from its `charon-pin` file:

~~~bash
git clone https://github.com/AeneasVerif/aeneas.git
cd aeneas
git checkout ce1708ef1d383a887191e8e9544378991dd67668
make setup-charon
make
export PATH="$PWD/bin:$PWD/charon/bin:$PATH"

charon version
charon toolchain-version
aeneas -version
~~~

The expected outputs are Charon `0.1.212`, Rust
`nightly-2026-06-01`, and Aeneas `ce1708e`. From the `cryptography`
repository root, the reproduction script applies all five overlays, runs the
Rust library tests, performs five dependency-closed Charon/Aeneas extractions,
and reverses the overlays on exit:

~~~bash
formal-verification/scripts/reproduce-translations.sh
~~~

Raw `.llbc` and Lean results are written beneath the ignored
`formal-verification/generated/` directory. Pass a nonexistent output path as
the first argument to put them elsewhere. The script refuses to overwrite an
existing output directory or to patch modified secp256r1 source files. Its
stable roots are recorded directly in the script.

The whole patched Rust module still reaches unrelated Aeneas/library-model
gaps around other iterator-heavy APIs and `OnceLock`; the script therefore
uses dependency-closed roots for the verified surface. The core output contains
the optimized square, the three genuine Rust inversion loops, the original
curve formulas, and the scalar/table/batch loops, with no generated `sorry`,
`admit`, or external axiom templates.

The scalar extraction uses the separate
`Secp256r1ScalarSerialization` namespace. The field and point generated files
committed to this project are incremental slices of their
dependency-closed Aeneas output because their unchanged field/curve
dependencies already exist in `VerificationApi`; this de-duplication is part
of the reviewed translation-artifact boundary. Regenerating the scalar types
also requires retaining the explicit, uniquely named discriminator expansion
described in the build section so the scalar and point extracts can share the
umbrella environment.

The script checks that the reproduced core `Types.lean` and `Funs.lean`, and
the scalar serialization `Funs.lean`, are byte-for-byte equal to their
committed counterparts. The sole integration edit to the raw scalar
`Types.lean` is recorded separately in `scalar-types-integration.patch`; the
script applies it as a stream and checks that its result is byte-for-byte
equal to the committed type file, while leaving the raw generated file
unchanged. From the raw scalar output directory it can also be replayed with
`git apply /path/to/scalar-types-integration.patch`.

The script reproduces the raw dependency-closed translations for inspection;
it intentionally does not overwrite these reviewed incremental files. Updating
the committed generated APIs remains a review step, followed by a full
`lake build`.

## Build and file guide

~~~bash
cd formal-verification
lake build
~~~

`lake-manifest.json` pins the complete dependency graph. `lake update` is a
maintainer operation when intentionally changing dependencies and is not
required for a normal build. To build the proofs and run the optional cvc5
checks when cvc5 is installed:

~~~bash
scripts/check.sh
~~~

The `.gitignore` excludes `.lake/`, raw `.llbc`, and reproduction output. No
compiled Lean, Aeneas, Charon, or Cargo artifacts are required in the commit.

`Secp256r1.lean` is the umbrella import for the core proofs and all three codec
proofs. There is one integration-only adjustment in
`ScalarSerializationApi/Types.lean`: two dependency-closed Aeneas extracts
using `@[discriminant isize]` choose the same anonymous global instance name.
The scalar file therefore spells out the attribute's two-tag discriminator
reader and instance with a unique name. The tag values (`Big = 0`,
`Little = 1`) and generated evaluator semantics are unchanged.

Important files:

- VerificationApi/Types.lean and Funs.lean: generated by Aeneas;
- Primality.lean: explicit primality certificate;
- FieldQuotient.lean: unrestricted semantic quotient;
- CanonicalField.lean: canonical carrier and transported Mathlib field;
- AddSubNegSpec.lean, MulSpec.lean, and SquareSpec.lean: exact generated
  arithmetic refinements;
- InvertPrimitiveSpecs.lean: parity and shift facts;
- InvertMontgomeryBoundary.lean: proved public inversion boundary;
- BinaryGcdLoopBoundary.lean: exact contracts for the three translated loops
  and the proved non-loop tail;
- BinaryGcdProof.lean: termination, invariant preservation, and the complete
  binary-GCD inversion proof;
- InvertSpec.lean: exact binary-GCD obligation and lifting theorem;
- RustRefinesField.lean: final record naming every generated entry point;
- ImplementationProof.lean: unconditional zero/one, ring-operation, and
  inversion refinement theorem;
- FieldOperationalEquiv.lean: evaluator-backed field structure and explicit
  `RingEquiv` to `ZMod p`;
- P256Curve.lean: exact coefficients, discriminant, generator, and generated
  Montgomery-constant correspondence;
- CurveRepresentations.lean: affine subtype equivalence, sentinel-aware
  projective semantic quotient, and Mathlib affine/Jacobian equivalences;
- CurveFormulaSpec.lean and CurveFormulaSemantics.lean: algebraic formula
  identities, invariant closure, and Mathlib point-law semantics;
- CurveFieldPrimitiveSpec.lean and CurveGeneratedFormulaSpec.lean: exact
  field-primitive and branch-for-branch generated execution boundary;
- CurveOperationalQuotient.lean and CurveGeneratedOperationSpec.lean:
  evaluator-induced quotient addition and its unconditional specification;
- CurveBaseChangeEquiv.lean: additive base-change equivalences to standard
  P-256 over `ZMod p`;
- CurveImplementationProof.lean: public structural theorem, exact generated
  addition/doubling theorems, and final operational `AddEquiv`s;
- CurveMixedAddSpec.lean: exact evaluator, closure, and point-law theorem for
  generated projective-affine mixed addition;
- ScalarEncoding.lean: big-endian byte/prefix and nibble semantics;
- ScalarMulSpec.lean, ScalarBatchNormalizeSpec.lean, and
  ScalarByteLoopSpec.lean: table construction, generated batch normalization,
  and the complete translated byte loop;
- ScalarOperationalQuotient.lean: evaluator-induced quotient action and its
  natural and conditional modular bilinearity laws;
- ScalarMulImplementationProof.lean: end-to-end generated evaluator theorem
  and the concrete quotient scalar operation;
- FieldSerializationApi/Funs.lean: incremental generated field byte-codec
  evaluators;
- FieldSerializationSpec.lean: exact field parser/serializer semantics,
  canonical rejection, literal roundtrips, and parity-bit location;
- ScalarSerializationApi/Types.lean and Funs.lean: scalar byte-codec extraction
  in its separate namespace, with the explicit discriminator-name integration
  shim described above;
- ScalarMontgomerySpec.lean: scalar Montgomery multiplication, reduction,
  encoding, and decoding boundary;
- ScalarSerializationSpec.lean: canonical and reduced scalar parsing,
  big-/little-endian normalization, serialization, and exact roundtrips;
- CurveToAffineSpec.lean: exact generated projective-to-affine normalization;
- PointSerializationApi/Types.lean, Funs.lean, and CompressedFuns.lean:
  incremental generated uncompressed/compressed point-codec evaluators;
- PointSerializationSpec.lean: uncompressed layout, finite curve check and
  constructor, finite/identity roundtrips, and projective serialization
  boundary;
- FieldSqrtMath.lean and FieldPowSpec.lean: square-root algebra and exact
  generated 256-bit exponentiation/square-root evaluation;
- CompressedPointSerializationSpec.lean: parity selection and end-to-end
  finite compressed affine roundtrip;
- smt/*.smt2 and scripts/check-serialization-smt.sh: optional independent
  cvc5 byte-layout, parity, and one-subtraction regression checks.

The project-owned generated and proof files contain no sorry, admit, or custom
axiom declaration. Their printed axiom audits report only Lean/Mathlib's
standard `propext`, `Classical.choice`, and `Quot.sound`. A full build also
replays three `sorry` warnings from upstream Aeneas Slice/StringIter models;
none is used by the audited field, curve, scalar-multiplication, or
serialization declarations.
