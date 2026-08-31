#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd "$(dirname "$0")/.." && pwd)"
repo_dir="$(cd "$project_dir/.." && pwd)"
output_arg="${1:-$project_dir/generated}"

if [[ -e "$output_arg" ]]; then
  printf 'refusing to overwrite existing output: %s\n' "$output_arg" >&2
  exit 1
fi

for tool in git cargo charon aeneas cmp patch; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    printf 'required tool not found: %s\n' "$tool" >&2
    exit 1
  fi
done

charon_version="$(charon version)"
charon_toolchain="$(charon toolchain-version)"
aeneas_version="$(aeneas -version)"

if [[ "$charon_version" != "0.1.212" ]]; then
  printf 'expected Charon 0.1.212, found %s\n' "$charon_version" >&2
  exit 1
fi
if [[ "$charon_toolchain" != "nightly-2026-06-01" ]]; then
  printf 'expected Charon Rust toolchain nightly-2026-06-01, found %s\n' \
    "$charon_toolchain" >&2
  exit 1
fi
if [[ "$aeneas_version" != "aeneas ce1708e" ]]; then
  printf 'expected Aeneas translator ce1708e, found %s\n' "$aeneas_version" >&2
  exit 1
fi

source_paths=(
  secp256r1/src/field.rs
  secp256r1/src/group.rs
  secp256r1/src/scalar.rs
)

cd "$repo_dir"
if ! git diff --quiet -- "${source_paths[@]}" ||
   ! git diff --cached --quiet -- "${source_paths[@]}"; then
  printf '%s\n' 'refusing to patch: secp256r1 translation sources are modified' >&2
  exit 1
fi

mkdir -p "$output_arg"
output_dir="$(cd "$output_arg" && pwd)"

applied_patches=()

restore_sources() {
  local index
  for ((index=${#applied_patches[@]} - 1; index >= 0; index--)); do
    git apply --reverse "${applied_patches[index]}"
  done
}
trap restore_sources EXIT

apply_overlay() {
  local patch="$1"
  git apply "$patch"
  applied_patches+=("$patch")
}

extract() {
  local label="$1"
  local namespace="$2"
  local subdir="$3"
  shift 3

  local llbc="$output_dir/$label.llbc"
  local lean_output="$output_dir/$label"
  local charon_args=()
  local root

  for root in "$@"; do
    charon_args+=("--start-from=$root")
  done

  mkdir -p "$lean_output"
  (
    cd "$repo_dir/secp256r1"
    charon cargo --preset=aeneas \
      "${charon_args[@]}" \
      "--dest-file=$llbc" \
      -- --lib
  )
  aeneas -backend lean "$llbc" \
    -dest "$lean_output" \
    -subdir "$subdir" \
    -split-files \
    -namespace "$namespace" \
    -no-progress-bar
}

require_exact_match() {
  local committed="$1"
  local reproduced="$2"
  if ! cmp -s "$committed" "$reproduced"; then
    printf 'reproduced translation differs from committed file: %s\n' \
      "$committed" >&2
    return 1
  fi
}

require_patched_exact_match() {
  local committed="$1"
  local reproduced="$2"
  local integration_patch="$3"
  if ! patch --batch --silent --output=- "$reproduced" \
      < "$integration_patch" | cmp -s "$committed" -; then
    printf 'integrated translation differs from committed file: %s\n' \
      "$committed" >&2
    return 1
  fi
}

apply_overlay formal-verification/field-aeneas.patch
apply_overlay formal-verification/curve-aeneas.patch

extract core Secp256r1 /Secp256r1/VerificationApi \
  crate::field::verification_add \
  crate::field::verification_sub \
  crate::field::verification_mul \
  crate::field::verification_neg \
  crate::field::verification_invert \
  crate::field::verification_from_canonical_limbs \
  crate::field::verification_montgomery_limbs \
  crate::field::verification_zero \
  crate::field::verification_one \
  crate::group::verification_affine_identity \
  crate::group::verification_affine_generator \
  crate::group::verification_affine_is_on_curve \
  crate::group::verification_projective_identity \
  crate::group::verification_projective_generator \
  crate::group::verification_to_affine \
  crate::group::verification_double \
  crate::group::verification_add \
  crate::group::verification_add_mixed \
  crate::group::verification_mul_scalar_vartime

require_exact_match \
  "$project_dir/Secp256r1/VerificationApi/Types.lean" \
  "$output_dir/core/Secp256r1/VerificationApi/Types.lean"
require_exact_match \
  "$project_dir/Secp256r1/VerificationApi/Funs.lean" \
  "$output_dir/core/Secp256r1/VerificationApi/Funs.lean"

apply_overlay formal-verification/field-serialization-aeneas.patch

extract field-serialization Secp256r1 /Secp256r1/FieldSerializationApi \
  crate::field::verification_from_be_bytes \
  crate::field::verification_to_be_bytes

apply_overlay formal-verification/scalar-bytes-aeneas.patch

extract scalar-serialization Secp256r1ScalarSerialization \
  /Secp256r1/ScalarSerializationApi \
  crate::scalar::verification_scalar_from_bytes \
  crate::scalar::verification_scalar_from_bytes_reduced \
  crate::scalar::verification_scalar_to_be_bytes \
  crate::scalar::verification_scalar_montgomery_limbs \
  crate::scalar::verification_scalar_limbs_from_be_bytes \
  crate::scalar::verification_scalar_be_bytes_from_limbs

require_exact_match \
  "$project_dir/Secp256r1/ScalarSerializationApi/Funs.lean" \
  "$output_dir/scalar-serialization/Secp256r1/ScalarSerializationApi/Funs.lean"
require_patched_exact_match \
  "$project_dir/Secp256r1/ScalarSerializationApi/Types.lean" \
  "$output_dir/scalar-serialization/Secp256r1/ScalarSerializationApi/Types.lean" \
  "$project_dir/scalar-types-integration.patch"

apply_overlay formal-verification/point-serialization-aeneas.patch

cargo test --locked --lib -p solana-secp256r1

extract point-uncompressed Secp256r1 /Secp256r1/PointSerializationApi \
  crate::group::verification_affine_to_uncompressed \
  crate::group::verification_affine_from_uncompressed \
  crate::group::verification_projective_to_uncompressed

extract point-compressed Secp256r1 /Secp256r1/CompressedPointSerializationApi \
  crate::group::verification_affine_to_compressed \
  crate::group::verification_affine_from_compressed

printf 'raw translations written to %s\n' "$output_dir"
printf '%s\n' 'verification overlays removed from the Rust source tree'
