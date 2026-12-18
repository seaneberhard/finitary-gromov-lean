# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{\log 10001}{\log 10000}>2.
$$

`certified_gain_range` proves the three conclusions of
[Certificate](PowerGap/Certificate.lean) with a single absolute
$c>0$ for all $0<\alpha\le\alpha_{\ast}$. `certified_gain`
specializes to the endpoint and `gain_diameter` bounds the
Cayley diameter. The namespace is `BGT.Gap.Power`.

## Reading the proof

| Part | Files | Main result |
| --- | --- | --- |
| Formulation | [Certificate](PowerGap/Certificate.lean), [Witness](PowerGap/Witness.lean) | The certificate includes both groups of examples and a short series in any group. |
| Analysis on one ball | [Model](PowerGap/Model.lean), [details](NOTES.md#low-rank-approximation-from-a-single-ball) | A projection of rank at most $2k+4$ retains all generator displacements. |
| Restart | [Lost](PowerGap/Lost.lean), [Reentry](PowerGap/Reentry.lean), [LayersCost](PowerGap/LayersCost.lean), [Angles](PowerGap/Angles.lean) | A generating set obtained by taking commutators admits a full ball in the old short ball. |
| Least counterexample | [Trial](PowerGap/Trial.lean), [TwoSides](PowerGap/TwoSides.lean), [Discrete](PowerGap/Discrete.lean), [Obstruction](PowerGap/Obstruction.lean) | Short words near the identity in the compressed action would permit descent on both the kernel and the quotient. |
| Operators | [Local](PowerGap/Local.lean), [Matrices](PowerGap/Matrices.lean) | The compressed words give separated contractions. The operator norm covering estimate costs at most $16(2k+4)^2$ bits. |
| Rotations | [Saving](PowerGap/Saving.lean), [RotationTheorem](PowerGap/RotationTheorem.lean) | A cover of long products saves a fixed power of the dimension in the logarithm of the packing number. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Iteration](PowerGap/Iteration.lean), [Gain](PowerGap/Gain.lean) | The rotation bound allows $K=10001$ when $q=10000$. |
| Real radii | [Slots](PowerGap/Slots.lean), [Exchange](PowerGap/Exchange.lean), [Upgrade](PowerGap/Upgrade.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

In [Iteration](PowerGap/Iteration.lean) put $q=10000$, $m_i=M q^i$,
$L_i=2^{m_i}$ and $k_i=K^i$. At each level the hypothesis
$|S^{2L_i^{5021}}|< L_i^{k_i}$ gives a short chain with witnesses
in $S^{2L_i^{5020}}$, provided the matrix estimate holds at the
preceding levels. See [the exact matrix statement](NOTES.md#matrix-packing-and-the-inductive-step).

[Upgrade](PowerGap/Upgrade.lean) gives the exponent and coefficient
for $1\le\alpha\le4$, $q^\alpha\le qK$, $1\le K\le q^3$, $M\ge100$.
The coefficient is

$$
c=\frac{M}{100(10^{10}M)^\alpha}.
$$

For the current certificate $K=10001$, so
$q^{\alpha_{\ast}}=qK$. The proof supplies an existential choice of
$M$, hence of $c$. Downward closure also handles $0<\alpha<1$.
The implications `cubic_of_packing` and `quartic_of_packing`
remain conditional on stronger matrix estimates.

## The rotation bound

[RotationTheorem](PowerGap/RotationTheorem.lean) proves
[RotationSaving](PowerGap/Saving.lean) and [Gain](PowerGap/Gain.lean)
converts it into the stated growth range. For the precise separation,
horizon, radii and cardinality assumptions see the
[statement in the notes](NOTES.md#a-sufficient-estimate-for-a-strict-gain).
The proof has four main steps.

1. [Selection](PowerGap/Selection.lean) passes to blocks with no
   inexpensive splitting. [Scalar selection](NOTES.md#scalar-blocks)
   makes the approximately commuting operators close to a scalar
   algebra outside a small exceptional space.
2. [Tensor sampling](PowerGap/FlatHarmonic.lean) and
   [moment comparison](PowerGap/DesignBlock.lean) yield a word with
   positive trace and [few approximate commutants](PowerGap/CountingBlock.lean).
3. [Testing one input at a time](NOTES.md#testing-one-input-at-a-time)
   reduces the count to a statement on the sphere.
   [OneInput](PowerGap/OneInput.lean) extracts a single transverse
   Gaussian field if this statement fails.
4. [SignedVariance](PowerGap/SignedVariance.lean) permits sampling the
   field on a low-dimensional subspace.
   [SamplePrice](PowerGap/SamplePrice.lean) then bounds the cost of
   recording enough columns to reconstruct each rotation to fixed
   accuracy. This contradicts the lower bound from selection.

[Source credits and additional results](NOTES.md) include a separate
proof using the growth theorem in Gupta's library.

## Reproduction

Starting from the repository root with Git and elan installed, run

```sh
cd powergap
bash scripts/check.sh
```

The script runs `lake build PowerGap`, checks every module is present,
prints the selected theorem types and axiom dependencies and audits all
local theorems for nonstandard axioms. The allowed ones are
`propext`, `Classical.choice` and `Quot.sound`. An optional full replay
of the imported library in Lean’s kernel is available with
`bash scripts/check.sh --fresh`. It may take substantially longer.
Keep [lake-manifest.json](lake-manifest.json) unchanged. A first build needs
network access for the pinned Git sources and may require substantial
time and disk space. The root-level `lake build` checks Vtlean separately.

[Verification](../VERIFICATION.md) records the tested release candidates.

## Dependencies

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The files in this subproject use the [Apache 2.0 license](LICENSE).
