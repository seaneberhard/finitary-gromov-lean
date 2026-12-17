#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Each source module must also be exposed by the public entry point and
# explicitly imported in full by the axiom audit.
for f in PowerGap/*.lean; do
  name=${f#PowerGap/}
  name=${name%.lean}
  grep -Fqx "public import PowerGap.$name" PowerGap.lean
  grep -Fqx "import all PowerGap.$name" scripts/Audit.lean
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|sorryAx|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' PowerGap.lean PowerGap/*.lean; then
  echo "Unexpected placeholder, added axiom or compiler-dependent decision." >&2
  exit 1
fi
lean --version
lake build PowerGap
lake env lean -DwarningAsError=true scripts/Audit.lean
if [[ "${1:-}" = "--fresh" ]]; then
  lake env leanchecker --fresh -v PowerGap
fi
