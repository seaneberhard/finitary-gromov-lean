#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean --version
lake build
audit="$(lake env lean scripts/AuditNonVN.lean)" || { printf '%s\n' "$audit"; exit 1; }
printf '%s\n' "$audit"
if grep -Eq 'sorryAx|declaration uses .sorry.' <<< "$audit"; then
  echo 'A declaration depends on sorryAx.' >&2
  exit 1
fi
if grep -En '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' Vtlean/NonVN/*.lean; then
  echo 'Check a possible placeholder above.' >&2
  exit 1
fi
# Require an audit for every requested name. Reject any unexpected axiom.
total=$(grep -c '^#print axioms ' scripts/AuditNonVN.lean)
accepted=$(grep -Ec "^'[^']+' (depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]|does not depend on any axioms)$" <<< "$audit" || true)
if [[ $accepted -ne $total ]]; then
  echo "Expected $total standard-axiom audits, received $accepted." >&2
  exit 1
fi
printf 'Verified %s axiom reports.\n' "$accepted"
lake env lean scripts/TraceNonVN.lean
