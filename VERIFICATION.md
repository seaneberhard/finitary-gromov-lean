# Verification of the growth milestone

**Common logarithmic exponent**

$$
0<\alpha\le 2+\frac{2489}{2511}.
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

## Relative diameter of finite simple groups

Corollary 1.3 of the PDF uses the unit ball $S=B_A(1)$ and the original
generating set $A$. [RatioBetween](powergap/PowerGap/RatioBetween.lean)
bounds the logarithm of the diameter with denominator $|S|$ when
the diameter exceeds two. [RatioDiameterConsequences](powergap/PowerGap/RatioDiameterConsequences.lean)
proves the version with $|A|$, the two statements for all diameters
with a cutoff of two, and the comparison with
[Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3).
`endpoint_relative_diameter` in [Main](powergap/PowerGap/Main.lean)
specializes the $|A|$ bound to the endpoint.

## Checks completed on 26 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 462,493 theorems across 7,201 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The [audit](powergap/scripts/Audit.lean) includes 1,034 individual type and
axiom reports. This list includes selected reports on the public theorems and
the packing argument. A separate pass checks the axioms of every local
declaration, including definitions and private lemmas. The only axioms reported by `certified_upto`,
`certified_endpoint`, `certified_relative_upto`,
`certified_relative_endpoint`, `endpoint_diameter` and `endpoint_relative_diameter` are `propext`, `Classical.choice`
and `Quot.sound`. Both builds report deprecation and linter warnings.
The PowerGap audit and fresh replay completed with exit status zero. The fresh replay applies to PowerGap and its imports.
It checks the formal proof. The accompanying PDF is a mathematical
exposition, with a section relating its estimates to the exact Lean
parameters.

PowerGap was rebuilt and replayed for this snapshot. The independent
Vtlean checks ran on 24 December 2026. Before and after this PowerGap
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
b2bdd2086730160979d05065153fbde5ed8478dbe08630dfd112ef9714915c38  -
17ffca7f2144bc1f272b588a69a888b968b304fe9cb0a43de76eb31a17d05332  paper/growth-gap.pdf
715acd9377968fe6146b6f68d5a1b116ff5edb612d56d99747c48e35e2313383  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

The [preceding public snapshot](https://github.com/seaneberhard/finitary-gromov-lean/blob/3f7506fbe3c6f11c07b5372cbbdb876ca492cae3/VERIFICATION.md)
records the verification of the common exponent $2+3719/3781$.
