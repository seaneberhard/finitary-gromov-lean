# Verification of the growth milestone

**Release candidate for the common logarithmic exponent**

$$
0<\alpha\le 2+\frac{61}{64}.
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

## Relative diameter revision on 23 December 2026

Corollary 1.3 in the PDF spells out the relative diameter consequence
of [`Ratio.RelativeCertificate.diameter`](powergap/PowerGap/RatioBetween.lean#L47-L66)
for diameter greater than two. The formal statement uses
$S=B_A(1)$. Replacing $|S|$ by $|A|$ weakens the upper bound since
$A\subseteq S$. The comparison with Breuillard–Tointon and the
all-diameters formulation are explained in the paper. The Lean inputs
and checks are unchanged from the [verified theorem snapshot](https://github.com/seaneberhard/finitary-gromov-lean/commit/f59e7c13d73183350ca244ac1139dfdcf2e50a86).
The PDF and TeX digests below identify the revised exposition.

## Checks on 22 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 195,322 theorems across 3,900 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The [audit](powergap/scripts/Audit.lean) includes 355 individual type and
axiom reports. This list includes selected reports on the public theorems and
the packing argument. A separate pass checks the axioms of every local
declaration, including definitions and private lemmas. The only axioms reported by `certified_upto`,
`certified_endpoint`, `certified_relative_upto`,
`certified_relative_endpoint` and `endpoint_diameter` are `propext`, `Classical.choice`
and `Quot.sound`. The Vtlean build includes existing deprecation and
linter warnings. The fresh replay applies to PowerGap and its imports.
It checks the formal proof. The accompanying PDF is a mathematical
exposition, with a section relating its estimates to the exact Lean
parameters.

PowerGap was rebuilt and replayed for this snapshot. The independent
Vtlean checks ran on 21 December 2026. Before and after this PowerGap
run, all 101 files used by Vtlean were compared byte for byte with
the inputs to that successful run. They include the toolchain pin,
manifest, Lake configuration, scripts, examples and Lean sources.
To check their joint SHA-256 digest, run the following in the repository
root with GNU tools.

```sh
export LC_ALL=C
find Vtlean Vtlean.lean examples scripts lakefile.toml lake-manifest.json lean-toolchain -type f | sort | xargs sha256sum | sha256sum
```

The expected digest is
`836a15bca89606ccae2c0294156f1e9853ed93087801a482285584922fcebb1d`.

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
7b85585e2d845843164bb5a9d6099a498671f853d04170aca403ea110047368a  -
3081a1813be460f8c14263bd3e3da2dfb6294c4aa64c45933983172db7aefbe8  paper/growth-gap.pdf
7035db7c6f9dae8b8809c53b7655e474fad433ada097fe6cebc5bde2b77c0947  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

An [earlier milestone](https://github.com/seaneberhard/finitary-gromov-lean/commit/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318)
proved the common bound through $2+11/19$. Its
[verification record](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/VERIFICATION.md)
includes the proof input and manuscript hashes.
