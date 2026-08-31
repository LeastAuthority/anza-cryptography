#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd "$(dirname "$0")/.." && pwd)"
byte_result="$(cvc5 --incremental --lang smt2 \
  "$project_dir/smt/serialization_byte_layout.smt2")"
scalar_result="$(cvc5 --lang smt2 \
  "$project_dir/smt/scalar_single_reduction.smt2")"

if [[ "$byte_result" != $'unsat\nunsat' ]]; then
  printf 'unexpected byte-layout result:\n%s\n' "$byte_result" >&2
  exit 1
fi
if [[ "$scalar_result" != 'unsat' ]]; then
  printf 'unexpected scalar-reduction result:\n%s\n' "$scalar_result" >&2
  exit 1
fi

printf '%s\n%s\n' "$byte_result" "$scalar_result"
