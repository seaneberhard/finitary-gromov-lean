#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Keep the previous package-level checks on the shared estimates.
./scripts/check-nonvn.sh

check_report() {
  local file="$1" output name count=0
  output="$(lake env lean "$file")" || { printf '%s\n' "$output" >&2; exit 1; }
  printf '%s\n' "$output"
  if grep -Eq 'sorryAx|declaration uses .sorry.|^.*: warning:' <<< "$output"; then
    echo "Unexpected warning or placeholder in $file." >&2
    exit 1
  fi
  while IFS= read -r name; do
    if ! grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"; then
      echo "Missing or unexpected axiom report for $name." >&2
      exit 1
    fi
    count=$((count+1))
  done < <(sed -n 's/^#print axioms //p' "$file")
  [[ $count -gt 0 ]]
  printf 'Verified %s axiom reports in %s.\n' "$count" "$file"
}

if grep -En '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' \
    Vtlean/FiniteSimple.lean Vtlean/FiniteSimple/*.lean scripts/{AuditFiniteSimple,TraceFiniteSimple,CheckA5}.lean; then
  echo 'Check a possible placeholder above.' >&2
  exit 1
fi
check_report scripts/AuditFiniteSimple.lean
lake env lean scripts/TraceFiniteSimple.lean

# The A₅ example is a separate test, and is never imported by Vtlean.
lake build Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
check_report scripts/CheckA5.lean
