# Verification of the growth milestone

**Release candidate for the common logarithmic exponent**

$$
0<\alpha\le 2+\frac{1}{79}.
$$

The [Lean certificate](powergap/PowerGap/Main.lean),
[statement](powergap/PowerGap/Certificate.lean),
[proof in natural language](paper/growth-gap.pdf) and
[TeX source](paper/growth-gap.tex) belong to the same snapshot.
The endpoint and the full range below it use one absolute positive
coefficient. Its explicit value is given in
[ExactPacking](powergap/PowerGap/ExactPacking.lean) and equation (1)
of the PDF.

## Checks on 18 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 4,636 theorems across 481 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The audit covers all theorem declarations in the local PowerGap proof
modules. The only axioms reported by `certified_upto`,
`certified_endpoint` and `endpoint_diameter` are `propext`, `Classical.choice`
and `Quot.sound`. The Vtlean build includes existing deprecation and
linter warnings. The fresh replay applies to PowerGap and its imports.
It checks the formal proof. The accompanying PDF is a mathematical
exposition, with a section relating its estimates to the exact Lean
parameters.

## Reproduce the milestone

Keep both manifests intact and use Git, Bash and elan. A first build
needs network access to fetch dependencies and sufficient space for
both toolchains and both Mathlib builds. From a clean checkout run

```sh
git rev-parse HEAD
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The combined script prints the verified commit and Git tree when the
checkout is clean at the beginning and end. With manually installed
toolchains set `VTLEAN_BIN` and `POWERGAP_BIN` to the two absolute
`bin` directories. For PowerGap alone run `bash scripts/check.sh --fresh`
inside `powergap/`.

## Identify the checked files

These SHA-256 digests identify the files at this milestone. Run the
commands from the repository root with Bash and GNU coreutils.

```sh
export LC_ALL=C
sha256sum powergap/lean-toolchain powergap/lakefile.toml powergap/lake-manifest.json powergap/PowerGap.lean powergap/PowerGap/*.lean powergap/scripts/Audit.lean powergap/scripts/check.sh | sha256sum
sha256sum paper/growth-gap.pdf paper/growth-gap.tex
sha256sum lake-manifest.json powergap/lake-manifest.json
```

The first line of output identifies the full set of PowerGap inputs
and its verification scripts. The remaining lines identify the supplied
PDF, source and lock files.

```text
689eb7f8a95204b241d3dc9b7dcfdae6f8bacf2f705c1e0c597595b7ed82e84a  -
dbd385bb9184d9f6ad22076fedfc96d92385a9edc4ca4d6cb2162196c01d397a  paper/growth-gap.pdf
0ba4a342ef3db754b5e04d2c94d2ba04f8ef63250ae1c7c5a7b334d4f423a70e  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

[Commit 66d1962](https://github.com/seaneberhard/finitary-gromov-lean/commit/66d19620a76c37f381af1d1cb472cd408192d218) also passed the clean combined checks with `--fresh` on 18 December 2026. Its Git tree is `ac70c3b889a872856391d3c73730e36d1503641b`. Its exponent and module count apply to that earlier snapshot.

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/66d19620a76c37f381af1d1cb472cd408192d218/VERIFICATION.md) are in the Git history.
