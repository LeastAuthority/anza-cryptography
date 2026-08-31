#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd "$(dirname "$0")/.." && pwd)"

cd "$project_dir"
lake build

if command -v cvc5 >/dev/null 2>&1; then
  "$project_dir/scripts/check-serialization-smt.sh"
else
  printf '%s\n' 'cvc5 not found; optional SMT regression checks skipped' >&2
fi
