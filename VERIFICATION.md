# Verification of the growth milestone

**Release candidate for the common logarithmic exponent**

$$
0<\alpha\le 2+\frac{5}{43}.
$$

The [Lean certificate](powergap/PowerGap/Main.lean),
[statement](powergap/PowerGap/Certificate.lean),
[proof in natural language](paper/growth-gap.pdf) and
[TeX source](paper/growth-gap.tex) belong to the same snapshot.
The absolute and relative results reach the same endpoint. The absolute
theorem uses one coefficient for the
full range of exponents. Its explicit value is given in
[ExactPacking](powergap/PowerGap/ExactPacking.lean) and equation (1)
of the PDF. The [relative theorem](powergap/PowerGap/RatioComplete.lean)
uses a second positive coefficient throughout that same range, chosen in
[RatioCertified](powergap/PowerGap/RatioCertified.lean). See also the
[two-radius statements](powergap/PowerGap/RatioBetween.lean).

## Checks on 18 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 6,189 theorems across 717 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The audit covers all theorem declarations in the local PowerGap proof
modules. The only axioms reported by `certified_upto`,
`certified_endpoint`, `certified_relative_upto`,
`certified_relative_endpoint` and `endpoint_diameter` are `propext`, `Classical.choice`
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
a7f87c26a8e28eec3756e5cf6edda42df07e009a454043d2ded805177746f0e4  -
e55184f577dcdc005db1409df06a1747a00865b89a921039c9d7637296034928  paper/growth-gap.pdf
57a31a18cc0c9312e65fc5addecbf7985be84780df6121a4be55d7bd096d5b64  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

[Commit 2e9c6c1](https://github.com/seaneberhard/finitary-gromov-lean/commit/2e9c6c11e5fde626de989615346b29094c962960) also passed the clean combined checks with `--fresh` on 18 December 2026. Its Git tree is `3653d1b4797ebab8ba5575729481128d1acca236`. Its exponent and module count apply to that earlier snapshot.

[Earlier verification records](https://github.com/seaneberhard/finitary-gromov-lean/blob/2e9c6c11e5fde626de989615346b29094c962960/VERIFICATION.md) are in the Git history.
