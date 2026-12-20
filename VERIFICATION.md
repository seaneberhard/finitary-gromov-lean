# Verification of the growth milestone

**Release candidate for the common logarithmic exponent**

$$
0<\alpha\le 2+\frac{9}{16}.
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

## Checks on 20 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 10,540 theorems across 1,462 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The [audit](powergap/scripts/Audit.lean) includes 3,699 individual type and
axiom reports. A separate pass covers all theorem declarations in the
local PowerGap proof modules. The only axioms reported by `certified_upto`,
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
4d163c8a9397ece11be2cf5b91299f9cd0e3704c8f79c409a455482fde8f29a9  -
5ac0054adbb691acb8419615a72e544058749044f8947fa041b9a81945de67de  paper/growth-gap.pdf
4340159190291072a4add7fab66e57fece5d9b0d6f8dd3df22c1101d60571656  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

The [preceding milestone](https://github.com/seaneberhard/finitary-gromov-lean/commit/11cb4c39822830d177decc6546dc29354d8480a8)
proved the common bound through $2+7/13$. Its
[verification record](https://github.com/seaneberhard/finitary-gromov-lean/blob/11cb4c39822830d177decc6546dc29354d8480a8/VERIFICATION.md)
includes the proof input and manuscript hashes.
