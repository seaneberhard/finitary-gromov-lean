# Verified proof snapshots

## Release candidate for the common range $0<\alpha\le2$

[Commit 2d2e58fe7e2494fc3f35e7d6a0209ce47616960d](https://github.com/seaneberhard/finitary-gromov-lean/commit/2d2e58fe7e2494fc3f35e7d6a0209ce47616960d)
passed both projects' regular checks on 17 December 2026. A fresh kernel
replay of PowerGap including its imports also passed. This is a tested
source revision. A release tag and an archival DOI are separate steps.

[The common short series](https://github.com/seaneberhard/finitary-gromov-lean/blob/2d2e58fe7e2494fc3f35e7d6a0209ce47616960d/powergap/PowerGap/LogSquare.lean) has witnesses at
$R^{1/10}$ under the hypothesis
$\log |B_A(R)|\le10^{-223}(\log R)^2$.
[The growth theorems](https://github.com/seaneberhard/finitary-gromov-lean/blob/2d2e58fe7e2494fc3f35e7d6a0209ce47616960d/powergap/PowerGap/Both.lean) apply to arbitrary finitely
generated groups outside virtual nilpotence and to nonabelian finite
simple groups through the Cayley diameter. [The range certificate](https://github.com/seaneberhard/finitary-gromov-lean/blob/2d2e58fe7e2494fc3f35e7d6a0209ce47616960d/powergap/PowerGap/Main.lean)
combines the results and proves them for every real $0<\alpha\le2$, with
the same coefficient. It also gives the diameter inequality at each
positive certified exponent.

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 413 theorems across 38 modules, fresh kernel replay |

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
git switch --detach 2d2e58fe7e2494fc3f35e7d6a0209ce47616960d
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The expected Git tree is `e9056532f4f6fb27b7c26f3380c61b3588996a8c`.
The SHA-256 digests of the two lock files are

```text
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/2d2e58fe7e2494fc3f35e7d6a0209ce47616960d/VERIFICATION.md) are archived in the Git history.

## Verify later revisions

For revisions containing the [combined script](scripts/check-release.sh),
run `bash scripts/check-release.sh` in the repository root. Append
`--fresh` to replay PowerGap and its imports as well. A successful
regular check for a later revision does not transfer a fresh replay
from an earlier one. Each commit message records its own tests.

With separate manual toolchain installations, set `VTLEAN_BIN` and
`POWERGAP_BIN` to the respective absolute `bin` directories before
running the combined script. With elan the two `lean-toolchain` files
select the required versions automatically.
