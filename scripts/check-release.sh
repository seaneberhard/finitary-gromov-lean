#!/usr/bin/env bash
# Run both proof projects with their own Lake manifests and Lean toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--fresh" ) ]]; then
  echo "Usage: bash scripts/check-release.sh [--fresh]" >&2
  exit 2
fi

# Source archives need no Git metadata. Only identify a build with a revision
# if the checkout was clean both before and after verification.
revision=""
if [[ -e .git ]] && git rev-parse --verify HEAD >/dev/null 2>&1 && [[ -z "$(git status --porcelain)" ]]; then
  revision=$(git rev-parse HEAD)
fi
echo "Running the Vtlean checks"
(
  export PATH="${VTLEAN_BIN:+$VTLEAN_BIN:}$PATH"
  bash scripts/check-finite-simple.sh
  lake env lean examples/WordDiameter.lean
)
echo "Running the PowerGap checks"
(
  export PATH="${POWERGAP_BIN:+$POWERGAP_BIN:}$PATH"
  cd powergap
  bash scripts/check.sh "$@"
)
if [[ -n "$revision" && "$revision" == "$(git rev-parse HEAD)" && -z "$(git status --porcelain)" ]]; then
  echo "Verified commit $revision"
  echo "Verified tree $(git rev-parse HEAD^{tree})"
else
  echo "Both checks passed for the working files. No clean commit was recorded."
fi
