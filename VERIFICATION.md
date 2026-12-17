# Verified proof snapshots

## Release candidate for 0 < α ≤ 2

[Commit a5dbe13c5248dda11a532c572a73e222043361fd](https://github.com/seaneberhard/finitary-gromov-lean/commit/a5dbe13c5248dda11a532c572a73e222043361fd)
passed both projects' regular checks on 17 December 2026. A fresh kernel
replay of PowerGap including its imports also passed. This is a tested
source revision. A release tag and an archival DOI are separate steps.

[The range certificate](https://github.com/seaneberhard/finitary-gromov-lean/blob/a5dbe13c5248dda11a532c572a73e222043361fd/powergap/PowerGap/Main.lean) proves, with the same coefficient for every real $0<\alpha\le2$,
the [three statements](https://github.com/seaneberhard/finitary-gromov-lean/blob/a5dbe13c5248dda11a532c572a73e222043361fd/powergap/PowerGap/Certificate.lean) about a common short series, arbitrary groups outside
virtual nilpotence, and nonabelian finite simple groups through their
diameter. The series has witnesses at $R^{1/10}$ under the hypothesis
$\log |B_A(R)|\le10^{-34}(\log R)^\alpha$. The diameter inequality at
the endpoint is $\log\mathrm{diam}(G,A)\le 10^{17}\sqrt{\log|G|}$.

The [transfer theorem](https://github.com/seaneberhard/finitary-gromov-lean/blob/a5dbe13c5248dda11a532c572a73e222043361fd/powergap/PowerGap/Upgrade.lean) uses an explicit
[matrix packing premise](https://github.com/seaneberhard/finitary-gromov-lean/blob/a5dbe13c5248dda11a532c572a73e222043361fd/powergap/PowerGap/Matrices.lean).
The cubic and quartic implications still require this premise.
The unconditional proof uses elementary packing at the quadratic endpoint.

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 1,473 theorems across 130 modules, fresh kernel replay |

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
git switch --detach a5dbe13c5248dda11a532c572a73e222043361fd
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The expected Git tree is `c6d20284d8016ac7cbaff74969fc74ff6e325293`.
The SHA-256 digests of the two lock files are

```text
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/a5dbe13c5248dda11a532c572a73e222043361fd/VERIFICATION.md) are archived in the Git history.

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
