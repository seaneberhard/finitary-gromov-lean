# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{300000}{293600}=2+\frac{8}{367}.
$$

`certified_upto` proves the three conclusions of
[Certificate](PowerGap/Certificate.lean) with a single absolute
$c>0$ for all $0<\alpha\le\alpha_{\ast}$. `certified_endpoint`
specializes to the endpoint and `endpoint_diameter` bounds the
Cayley diameter. The namespace is `BGT.Gap.Power`.

## Reading the proof

| Part | Files | Main result |
| --- | --- | --- |
| Formulation | [Certificate](PowerGap/Certificate.lean), [Witness](PowerGap/Witness.lean) | The certificate includes both groups of examples and a short series in any group. |
| Analysis on one ball | [Model](PowerGap/Model.lean), [details](NOTES.md#low-rank-approximation-from-a-single-ball) | A projection of rank at most $2k+4$ retains all generator displacements. |
| Restart | [Lost](PowerGap/Lost.lean), [Reentry](PowerGap/Reentry.lean), [LayersCost](PowerGap/LayersCost.lean), [Angles](PowerGap/Angles.lean) | A generating set obtained by taking commutators admits a full ball in the old short ball. |
| Least counterexample | [Trial](PowerGap/Trial.lean), [TwoSides](PowerGap/TwoSides.lean), [Discrete](PowerGap/Discrete.lean), [Obstruction](PowerGap/Obstruction.lean) | Short words near the identity in the compressed action would permit descent on both the kernel and the quotient. |
| Operators | [Local](PowerGap/Local.lean), [Matrices](PowerGap/Matrices.lean) | The compressed words give separated contractions. The operator norm covering estimate costs at most $16(2k+4)^2$ bits. |
| Rotations | [RotationTheorem](PowerGap/RotationTheorem.lean), [ExactPacking](PowerGap/ExactPacking.lean) | A cover of long products saves a fixed power of the dimension in the logarithm of the packing number. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Fractional](PowerGap/Fractional.lean), [TightRound](PowerGap/TightRound.lean) | Round each dimension separately to retain the full power saving. |
| Real radii | [Slots](PowerGap/Slots.lean), [FractionalExchange](PowerGap/FractionalExchange.lean), [DimensionTransfer](PowerGap/DimensionTransfer.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

Put $q=10000$, $D=300000$, $E=293600$, and $H=285000$.
At each integer $t\ge600001$, the rotation theorem has dimension
bound $t^D$, word horizon $2^{t^H}$, and packing bound $2^{t^{D+E}}$.
Set

$$
K=q^{D/E},\quad m_i=M q^i,\quad L_i=2^{m_i},\quad k_i=\lfloor K^i\rfloor.
$$

The hypothesis $|S^{2L_i^{5021}}|< L_i^{k_i}$ gives a short chain with
witnesses in $S^{2L_i^{5020}}$. The starting parameters and coefficient
are explicit in [ExactPacking](PowerGap/ExactPacking.lean).

$$
N=2\cdot10^9+600001^D,\quad M=4N^2,\quad
c=\frac{M}{100(10^{10} M)^{\alpha_{\ast}}}.
$$

At the step from $i$ to $i+1$ choose the least $t$ with $Nk_i\le t^D$.
Then $t^D\le 2Nk_i$. From $k_i^E\le q^{iD}$ we get
$t^H\le t^E\le 2Nq^i\le m_i$ and $t^{D+E}\le m_i k_i$.
Thus the same $t$ meets the requirements on the word horizon
and packing number. [DimensionTransfer](PowerGap/DimensionTransfer.lean)
gives the exact exponent $1+D/E$. The argument works whenever
$1\le H\le E\le D\le 2E$ and the corresponding rotation estimate holds
for all integers $t\ge T$, taking $T\ge 2D+1$ and $N=2\cdot10^9+T^D$.
The implications `cubic_of_packing` and `quartic_of_packing`
remain conditional on stronger matrix estimates.

## The rotation bound

[ExactPacking](PowerGap/ExactPacking.lean) proves `packing_exact` using
the contradiction in [RotationTheorem](PowerGap/RotationTheorem.lean).
See [the precise hypotheses](NOTES.md#a-sufficient-estimate-for-a-strict-gain)
for the separation, word horizon and covering assumptions.
The proof has four main steps.

1. [Selection](PowerGap/Selection.lean) passes to blocks with no
   inexpensive splitting. [Scalar selection](NOTES.md#scalar-blocks)
   makes the approximately commuting operators close to a scalar
   algebra outside a small exceptional space.
2. A [one-sided code bound](PowerGap/OneSidedCode.lean) finds a pair
   of matrices with an inner product of at least $t^{-3204}$. Its cost is
   at most $d t^{293596}$ bits in dimension $d$ by
   [LinearCode](PowerGap/LinearCode.lean). The
   [selection bound](PowerGap/DensityBudget.lean) leaves
   at least $d t^{293599}$ bits after adjustment. A second code tests the
   [exterior product of a graph](PowerGap/GraphVolume.lean). Together
   with the [phase comparison](PowerGap/PhaseCluster.lean), this gives
   [two possible starting words](PowerGap/StartingLetter.lean).
   [Recording a single vector](PowerGap/SingleRecord.lean) saves
   a factor in the cost of controlling a pair of tensor slots.
   [PeakVector](PowerGap/PeakVector.lean) squares the saving in the pair estimate.
   [Adding the coordinate basis](PowerGap/PaddedEnergy.lean) lets us
   [record the probes](PowerGap/ProbeCell.lean) to diameter $2^{-t^9}$
   throughout the full range of tensor orders.
   [Tensor sampling](PowerGap/FlatHarmonic.lean) and
   [moment comparison](PowerGap/DesignBlock.lean) use a
   [joint norm bound](PowerGap/EnergySpread.lean) on pair insertions.
   [PathMotion](PowerGap/PathMotion.lean) uses a single allowance for
   repeated reductions along each path of the tensor expansion. Insertions
   lower the tensor order and preserve the allowance. The residual term
   keeps the order and consumes one step. The resulting
   [precision bound](PowerGap/PathTransfer.lean) suffices to compare higher moments.
   [Completing the square](PowerGap/ResidualSquare.lean), followed by a
   [weighted choice of sample](PowerGap/WeightedRows.lean) and an
   [asymmetric moment recursion](PowerGap/AsymmetricMoment.lean), yields a word with
   positive trace and [few approximate commutants](PowerGap/CountingBlock.lean).
   The [small-ball argument](NOTES.md#counting-in-a-small-ball) separates the
   cost of the coarse centralizer net from the price of its refinement.
   [BlockScale](PowerGap/BlockScale.lean) uses the same dimension for
   the two counts.
3. [Testing one input at a time](NOTES.md#testing-one-input-at-a-time)
   reduces the count to a statement on the sphere.
   [BalancedBasis](PowerGap/BalancedBasis.lean) chooses a basis
   with a lower bound on the average trace test at every vector.
   [OneInput](PowerGap/OneInput.lean) extracts a single transverse
   Gaussian field if this statement fails.
4. [SignedVariance](PowerGap/SignedVariance.lean) permits sampling the
   field on a low-dimensional subspace. The
   [radial truncation](PowerGap/RadialField.lean) increases
   small transverse displacements before the spectral cut.
   The [skew test](PowerGap/ProjectedProbe.lean) compresses a
   skew map on both sides so it ignores the discarded component.
   [Restricting the field](PowerGap/RestrictedField.lean) allows
   [four sampling rounds](PowerGap/FourSamples.lean). Each round
   reduces the remaining rank by a factor of at least $t^{1650}$
   relative to the previous rank bound. The record contains the four
   input spaces and only the last remainder in addition to the original
   exceptional space. This costs at most $d t^{293595}$ bits. Selection requires
   at least $d t^{293598}$ bits for the same covering number.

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
