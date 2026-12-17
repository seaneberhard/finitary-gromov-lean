# PowerGap

[Main.lean](PowerGap/Main.lean) proves `certified_two` and
`certified_range`. The largest certified logarithmic exponent is
$\alpha=2$. For each $0<\alpha\le2$ the coefficient $10^{-34}$
works for the common short series and both growth conclusions.
The namespace is `BGT.Gap.Power`.

## Reading the proof

| Part | Files | Main result |
| --- | --- | --- |
| Formulation | [Certificate](PowerGap/Certificate.lean), [Witness](PowerGap/Witness.lean) | The certificate includes both groups of examples and a short series in any group. |
| Analysis on one ball | [Model](PowerGap/Model.lean), [details](NOTES.md#low-rank-approximation-from-a-single-ball) | A projection of rank at most $2k+4$ retains all generator displacements. |
| Restart | [Lost](PowerGap/Lost.lean), [Reentry](PowerGap/Reentry.lean), [LayersCost](PowerGap/LayersCost.lean), [Angles](PowerGap/Angles.lean) | A generating set obtained by taking commutators admits a full ball in the old short ball. |
| Least counterexample | [Trial](PowerGap/Trial.lean), [TwoSides](PowerGap/TwoSides.lean), [Discrete](PowerGap/Discrete.lean), [Obstruction](PowerGap/Obstruction.lean) | Short words near the identity in the compressed action would permit descent on both the kernel and the quotient. |
| Operators | [Local](PowerGap/Local.lean), [Matrices](PowerGap/Matrices.lean) | The compressed words give separated contractions. The operator norm covering estimate costs at most $16(2k+4)^2$ bits. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Iteration](PowerGap/Iteration.lean) | The one-scale bound gives a complete proof for $K=10000$. |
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

The unconditional choice $K=q$, $M=10^{12}$ yields $\alpha=2$ and
$c=10^{-34}$. Downward closure also handles $0<\alpha<1$.
For higher exponents `cubic_of_packing` and `quartic_of_packing`
are **conditional implications**. They require `MatrixBound` with
$K=q^2$ and $K=q^3$ respectively. The corresponding matrix bounds
remain open in this development.

The [symmetric rotation problem](NOTES.md#a-sufficient-estimate-for-a-strict-gain)
gives a more focused target for a strict gain. The checked implication
[`gain_of_rotations`](PowerGap/Gain.lean) requires the unproved hypothesis
[`RotationSaving`](PowerGap/Saving.lean). A further
[reduction to a single parameter](NOTES.md#a-one-parameter-obstruction)
identifies a family of finite-dimensional obstructions to this approach.
The [spectral cut and finite averaging lemmas](NOTES.md#spectral-cuts-and-averaging)
apply to these blocks. The [scalar selection theorem](NOTES.md#scalar-blocks)
controls almost commuting matrices after at most two restrictions.
The [adjusted obstruction](NOTES.md#the-adjusted-obstruction) retains both
packing bounds and gives a [two-slot covariance estimate](PowerGap/FlatPair.lean).
[Sign sampling](NOTES.md#sampling-a-tensor-with-signs) now gives a
[displacement estimate for flat harmonic tensors](PowerGap/FlatHarmonic.lean).
The unconditional range is unchanged.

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
