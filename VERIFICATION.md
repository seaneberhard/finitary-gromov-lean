# Verification of the growth milestone

**Release candidate for the common logarithmic exponent**

$$
0<\alpha\le1+\frac{300000}{299993}.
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
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 4,096 theorems across 421 modules, fresh kernel replay including dependencies |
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
95b98dd08f1d85ee0da0a518795dee94f6dda6ca72254b268cdca3b615a3c9b7  -
b0122ef0a4c76b436799e0cd17150fe683113bd1235a7514a499babea1b72188  paper/growth-gap.pdf
43038b69efa3b32bc1e3a5a4f4d5a63dece8f1c1e91e7f4104a83bce8ca37d4e  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

[Commit ae6316d](https://github.com/seaneberhard/finitary-gromov-lean/commit/ae6316dccfaa9f0fd95e9395e78eb76acf5115d1) also passed the combined checks with `--fresh` in a clean checkout on 18 December 2026. Its Git tree is `cfe46c066a095f44c6ee5a8c1afb6970b491c455`. The number of modules and the exponent in that release candidate apply to that earlier snapshot.

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/ae6316dccfaa9f0fd95e9395e78eb76acf5115d1/VERIFICATION.md) are in the Git history.
