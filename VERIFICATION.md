# Verified proof snapshots

## Release candidate for 0 < α ≤ 2

[Commit 9efb66ee9027e123c69f470043ba593b64b7a45e](https://github.com/seaneberhard/finitary-gromov-lean/commit/9efb66ee9027e123c69f470043ba593b64b7a45e)
passed both projects' regular checks on 17 December 2026. A fresh kernel
replay of PowerGap including its imports also passed. This is a tested
source revision. A release tag and an archival DOI are separate steps.

[The range certificate](https://github.com/seaneberhard/finitary-gromov-lean/blob/9efb66ee9027e123c69f470043ba593b64b7a45e/powergap/PowerGap/Main.lean) proves, with the same coefficient for every real $0<\alpha\le2$,
the [three statements](https://github.com/seaneberhard/finitary-gromov-lean/blob/9efb66ee9027e123c69f470043ba593b64b7a45e/powergap/PowerGap/Certificate.lean) about a common short series, arbitrary groups outside
virtual nilpotence, and nonabelian finite simple groups through their
diameter. The series has witnesses at $R^{1/10}$ under the hypothesis
$\log |B_A(R)|\le10^{-34}(\log R)^\alpha$. The diameter inequality at
the endpoint is $\log\mathrm{diam}(G,A)\le 10^{17}\sqrt{\log|G|}$.

The [transfer theorem](https://github.com/seaneberhard/finitary-gromov-lean/blob/9efb66ee9027e123c69f470043ba593b64b7a45e/powergap/PowerGap/Upgrade.lean) uses an explicit
[matrix packing premise](https://github.com/seaneberhard/finitary-gromov-lean/blob/9efb66ee9027e123c69f470043ba593b64b7a45e/powergap/PowerGap/Matrices.lean).
The cubic and quartic implications still require this premise.
The unconditional proof uses elementary packing at the quadratic endpoint.

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 880 theorems across 76 modules, fresh kernel replay |

The Vtlean build includes existing deprecation and linter warnings.
PowerGap's audit checks all theorem declarations in the local proof
modules and accepts only `propext`, `Classical.choice` and `Quot.sound`.
The additional fresh replay starts from an empty Lean environment. It
was run for PowerGap. Each count in the table is specific to this revision.

## Reproduce this exact commit

In a fresh checkout with Git, Bash and elan, keep both manifests intact.
The first run needs the pinned dependencies and sufficient space for
both toolchains and both Mathlib builds.

```sh
git switch --detach 9efb66ee9027e123c69f470043ba593b64b7a45e
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The expected Git tree is `58d19625f57806f8816cce1190e893822259e1f1`.
The SHA-256 digests of the two lock files are

```text
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/9efb66ee9027e123c69f470043ba593b64b7a45e/VERIFICATION.md) are archived in the Git history.

## Further checks at the same exponent

[34eeb3b](https://github.com/seaneberhard/finitary-gromov-lean/commit/34eeb3b9bbd2a5b90ad398980f70dd21cb983ea2) passed the PowerGap build, the audit of 1,120 theorems in 96 modules
and the fresh kernel replay. [326528d](https://github.com/seaneberhard/finitary-gromov-lean/commit/326528d6161b0aadb363aa0c18d246b5aa280ae2) changes only Markdown and passed both projects' combined regular
checks. Both revisions prove the same unconditional growth range.

## Verify later revisions

For revisions containing the [combined script](scripts/check-release.sh),
run `bash scripts/check-release.sh` in the repository root. Append
`--fresh` to replay PowerGap and its imports as well. A successful
regular check for a later revision does not transfer a fresh replay
from an earlier one. For exact test coverage, use the records above.

With separate manual toolchain installations, set `VTLEAN_BIN` and
`POWERGAP_BIN` to the respective absolute `bin` directories before
running the combined script. With elan the two `lean-toolchain` files
select the required versions automatically.
