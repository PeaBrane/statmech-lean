#!/usr/bin/env bash
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --fresh ) ]]; then
  printf '%s\n' 'Usage: ./check.sh [--fresh]' >&2
  exit 2
fi

lake build StatMech
lake env lean Examples.lean
if rg -n '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b' \
    StatMech.lean StatMech Examples.lean Axioms.lean -g '*.lean'; then
  printf '%s\n' 'Review the declarations above before relying on this build.' >&2
  exit 1
else
  status=$?
  [[ $status -eq 1 ]] || exit "$status"
fi

report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean Axioms.lean > "$report"
checked=$(awk '
  /^.*depends on axioms: \[/ {
    if (seen[$1]++) exit 1
    # Lean wraps the dependency list after a comma for long declaration names.
    while ($0 ~ /,$/) {
      if ((getline part) != 1 || part !~ /^ /) exit 1
      $0 = $0 part
    }
    if ($0 !~ /\]$/) exit 1
    sub(/^.*depends on axioms: \[/, "")
    sub(/\]$/, "")
    n = split($0, axioms, ", ")
    for (i = 1; i <= n; i++)
      if (axioms[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) exit 1
    next
  }
  /does not depend on any axioms$/ {
    if (seen[$1]++) exit 1
    next
  }
  { exit 1 }
  END { for (name in seen) nchecked++; print nchecked + 0 }
' "$report") || { cat "$report" >&2; exit 1; }

declared=$(rg --no-filename '^(theorem|lemma|@\[simp\] theorem) ' StatMech -g '*.lean' | wc -l)
if [[ $declared -ne $checked ]]; then
  printf '%s\n' 'Check Axioms.lean for missing or duplicate targets.' >&2
  exit 1
fi
printf 'Axiom audit passed for %d theorems.\n' "$checked"
if [[ ${1:-} == --fresh ]]; then
  lake env leanchecker --fresh --verbose StatMech
fi
