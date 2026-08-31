# Proof boundary

This document is the concise boundary for the secp256r1 formal-verification
project. The detailed theorem inventory and reproduction commands are in
[README.md](README.md).

## Source and proof provenance

- Source repository: this `cryptography` repository.
- Source revision used for extraction:
  `f14bc3f89f70a02ad64b933d04456b04d3b055b0`.
- Production source considered: `secp256r1/src/field.rs`,
  `secp256r1/src/group.rs`, `secp256r1/src/scalar.rs`, and the `Endianness`
  type in `secp256r1/src/lib.rs`.
- The five `*-aeneas.patch` files are verification overlays applied only for
  extraction. They add stable roots and rewrite unsupported control-flow
  syntax; they are not proposed production changes.
- Translation versions: Charon 0.1.212 (commit
  `9dd7f23c8458b2366ce0b5ca7529c5ad4c5fb350`), Aeneas translator
  `ce1708ef1d383a887191e8e9544378991dd67668`, and Rust
  nightly-2026-06-01.
- Lean support library: Aeneas
  `3b85a8f304e41c219c058752f14c1d6c88349e4f`. This committed revision
  contains the support-model changes that were present in the original local
  proof environment.
- Proof checker: Lean 4.30.0-rc2 with the Mathlib revision pinned through the
  Aeneas support-library dependency and `lake-manifest.json`.

The generated Lean evaluators committed here, rather than the Rust source by
itself, are the direct subjects of the Lean refinement theorems.

## Established functional claims

For canonical field representatives, the generated implementations of zero,
one, equality, addition, subtraction, multiplication, negation, optimized
squaring, and inversion refine arithmetic in `ZMod p`. The operational carrier
is ring-equivalent to Mathlib's P-256 base field. Field parsing and
serialization have exact acceptance, value, and roundtrip results.

For well-formed affine and projective representations, the concrete curve is
proved to be the standard P-256 Weierstrass curve. Generated projective
addition, doubling, mixed addition, projective-to-affine conversion, and
variable-base scalar multiplication refine the corresponding Mathlib point
operations. The evaluator-induced projective quotient is additively equivalent
to Mathlib's standard P-256 point group.

The variable-base scalar-multiplication result includes its 16-entry table,
batch normalization, byte/nibble loop, and raw 32-byte big-endian
natural-number semantics. Natural-number distributivity and composition are
proved. Laws modulo the P-256 scalar order are conditional on the explicit
premise that this order annihilates every curve point.

Field and scalar byte codecs, valid finite affine compressed and uncompressed
roundtrips, identity serialization behavior, projective uncompressed output,
and the field exponentiation used by compressed decoding have the results
described in the README.

Every claim above is a functional-correctness claim at the generated Aeneas
evaluator level and is subject to the representation and trust boundaries
below.

## Representation boundary

The field theorems quantify over four-limb values satisfying the canonical
bound `raw < p`. Curve theorems quantify over `AffineRep` and `ProjectiveRep`,
which encode canonical coordinates, exact Rust identity sentinels, and the
appropriate on-curve equation.

Covered operations prove closure individually. There is no whole-public-API
reachability theorem showing that every Rust value obtainable through every
constructor and operation belongs to these subtypes. No field or curve meaning
is claimed for arbitrary malformed internal structures.

## Not established

The following source behavior remains outside the current formal result:

- public scalar arithmetic (`Add`, `Sub`, `Mul`, `Neg`, `square`, `invert`,
  and `is_zero`) as end-to-end generated evaluators, scalar canonical closure,
  and a ring equivalence between the Rust scalar carrier and `ZMod N`;
- primality of the scalar order, the curve cardinality, cofactor one, generator
  order, cyclicity, or the unconditional premise `N • P = 0`;
- Rust projective equality, affine/projective negation, projective subtraction,
  fixed-base multiplication, double-scalar multiplication, multiscalar
  multiplication, and their window tables, allocation, and `OnceLock` paths;
- exhaustive all-input point-parser soundness and completeness, including a
  complete classification of noncanonical, off-curve, and nonsquare inputs;
- a composition theorem connecting the separately extracted scalar codec to
  the raw-byte group scalar-multiplication API;
- minor standalone APIs such as `FieldElement::from_u64`, generic raw
  Montgomery construction, point getters, `has_affine_x`, and some conversion
  wrappers; and
- all-input panic freedom, termination/resource bounds beyond covered
  evaluator runs, heap or stack bounds, and failure behavior under allocation
  exhaustion.

Rust does not implement a base-field `Div` operation. The proof establishes
multiplication and inversion; division on the Lean operational field is the
operation transported through its mathematical field structure.

## Trusted and excluded layers

The following are trusted or explicitly excluded rather than proved:

- semantic preservation of the five source overlays relative to the untouched
  Rust source;
- correctness of rustc/MIR-to-LLBC translation, Charon, and Aeneas;
- the Lean kernel, Mathlib, and their standard axioms;
- rustc/LLVM code generation and equivalence to native or SBF machine code;
- Rust's memory-safety implementation, allocator and `OnceLock` behavior;
- timing, cache, power, and other side channels; and
- syscall ABI dispatch, VM memory translation, compute charging, output
  writeback, and scalar-admission policy, because that adapter is not in this
  repository snapshot.

The optional cvc5 files check only byte layout, parity-bit placement, and the
single-subtraction scalar-reduction bound. Their results are regression checks
and are not imported into Lean.

## Meaning of a successful build

`lake build` typechecks the committed generated evaluator models and all
imported project proofs. Project-owned files contain no `sorry`, `admit`, or
custom axiom declaration. A successful build does not regenerate the models,
prove overlay equivalence, inspect the current Rust diff, or validate a compiled
binary. Those are separate provenance and integration obligations.
