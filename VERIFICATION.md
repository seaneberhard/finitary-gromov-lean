# Verified proof snapshots

## Release candidate for the one-ball result

[Commit c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec](https://github.com/seaneberhard/finitary-gromov-lean/commit/c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec)
passed both projects' regular checks on 17 December 2026. A fresh kernel
replay of PowerGap including its imports also passed. This is a tested
source revision. A release tag and an archival DOI are separate steps.

The new theorem [growth_outside](https://github.com/seaneberhard/finitary-gromov-lean/blob/c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec/powergap/PowerGap/Outside.lean)
gives the uniform bound $|B_A(R)|>\exp(R^{1/22}/6)$ at all real $R\ge1$
when the group is not virtually nilpotent and every finitely generated
perfect normal subgroup is finite. The same file covers residually soluble
groups. The [general alternative](https://github.com/seaneberhard/finitary-gromov-lean/blob/c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec/powergap/PowerGap/Alternative.lean)
specifies what the proof gives in the remaining case.

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 278 theorems across 29 modules, fresh kernel replay |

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
git switch --detach c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec
git rev-parse 'HEAD^{tree}'
bash scripts/check-finite-simple.sh
lake env lean examples/WordDiameter.lean
(cd powergap && bash scripts/check.sh --fresh)
```

The expected Git tree is `66960952c0bc5fcb9bf878fd4190852eb625aefb`.
The SHA-256 digests of the two lock files are

```text
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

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
