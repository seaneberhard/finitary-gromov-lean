#!/usr/bin/env bash
# Check the PowerGap project with its pinned Lean toolchain.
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
export PATH="${POWERGAP_BIN:+$POWERGAP_BIN:}$PATH"
bash powergap/scripts/check.sh "$@"
if [[ -n "$revision" && "$revision" == "$(git rev-parse HEAD)" && -z "$(git status --porcelain)" ]]; then
  echo "Verified commit $revision"
  echo "Verified tree $(git rev-parse HEAD^{tree})"
else
  echo "PowerGap checks passed for the working files. No clean commit was recorded."
fi
