#!/usr/bin/env bash
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --fresh ) ]]; then
  printf '%s\n' 'Usage: ./check.sh [--fresh]' >&2
  exit 2
fi

lake build StatMech
lake env lean Examples.lean
if rg -n '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b' \
    StatMech.lean StatMech OAI Examples.lean Axioms.lean -g '*.lean'; then
  printf '%s\n' 'Review the declarations above before relying on this build.' >&2
  exit 1
else
  status=$?
  [[ $status -eq 1 ]] || exit "$status"
fi

lake env lean Axioms.lean
if [[ ${1:-} == --fresh ]]; then
  lake env leanchecker --fresh --verbose StatMech
fi
