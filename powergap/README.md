# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{300000}{260600}=2+\frac{197}{1303}.
$$

`certified_upto` proves the three conclusions of
[Certificate](PowerGap/Certificate.lean) with a single absolute
$c>0$ for all $0<\alpha\le\alpha_{\ast}$. `certified_endpoint`
specializes to the endpoint and `endpoint_diameter` bounds the
Cayley diameter. The namespace is `BGT.Gap.Power`.

## The relative certificate

`certified_relative_upto` and `certified_relative_endpoint` use a second
positive coefficient, `Ratio.relativeCoefficient`, independent of the
group, marking, exponent and radii. Its existence is proved in
[RatioCertified](PowerGap/RatioCertified.lean). The explicit formula
below applies to the absolute theorem.

* [RatioCertificate](PowerGap/RatioCertificate.lean) gives the small-growth
  criterion and the two lower bounds with the initial marking in the denominator.
* [RatioBetween](PowerGap/RatioBetween.lean) gives the form between two
  real radii and the bound on the logarithm of the diameter in terms
  of $\log(|G|/|B_A(1)|)$ when the diameter is at least three.
* [RatioComplete](PowerGap/RatioComplete.lean) includes the local order
  test. [RatioUniverse](PowerGap/RatioUniverse.lean) defines the short
  series, virtual nilpotence and power-generator conclusions together.
* [Proof details](NOTES.md#relative-growth-and-the-cost-of-ascent)
  explain where the dependence on the marking disappears.

## Reading the proof

| Part | Files | Main result |
| --- | --- | --- |
| Formulation | [Certificate](PowerGap/Certificate.lean), [Witness](PowerGap/Witness.lean) | The certificate includes both groups of examples and a short series in any group. |
| Analysis on one ball | [Model](PowerGap/Model.lean), [details](NOTES.md#low-rank-approximation-from-a-single-ball) | A projection of rank at most $2k+4$ retains all generator displacements. |
| Restart | [Lost](PowerGap/Lost.lean), [Reentry](PowerGap/Reentry.lean), [LayersCost](PowerGap/LayersCost.lean), [Angles](PowerGap/Angles.lean) | A generating set obtained by taking commutators admits a full ball in the old short ball. |
| Least counterexample | [Trial](PowerGap/Trial.lean), [TwoSides](PowerGap/TwoSides.lean), [Discrete](PowerGap/Discrete.lean), [Obstruction](PowerGap/Obstruction.lean) | Short words near the identity in the compressed action would permit descent on both the kernel and the quotient. |
| Operators | [Local](PowerGap/Local.lean), [Matrices](PowerGap/Matrices.lean) | The compressed words give separated contractions. The operator norm covering estimate costs at most $16(2k+4)^2$ bits. |
| Rotations | [OrbitExclusion](PowerGap/OrbitExclusion.lean), [ExactPacking](PowerGap/ExactPacking.lean) | A cover of long products saves a fixed power of the dimension in the logarithm of the packing number. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Fractional](PowerGap/Fractional.lean), [TightRound](PowerGap/TightRound.lean) | Round each dimension separately to retain the full power saving. |
| Real radii | [Slots](PowerGap/Slots.lean), [FractionalExchange](PowerGap/FractionalExchange.lean), [DimensionTransfer](PowerGap/DimensionTransfer.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

Put $q=10000$, $D=300000$, $E=260600$, and $H=260600$.
At each integer $t\ge600001$, the rotation theorem has dimension
bound $t^D$, word horizon $2^{t^H}$, and packing bound $2^{t^{D+E}}$.
[FixedScales](PowerGap/FixedScales.lean) uses the same length
$2^{t^{260599}}$ at every step. At an enlarged parameter $u$ the
number of centers is at most $2^{u^{560604}}$ in the smaller problem.
[LateSelection](PowerGap/LateSelection.lean) uses the original dimension
bound $t^{300000}$ to limit how many splits can remain. This allows
[LatePacking](PowerGap/LatePacking.lean) to lift the separated words
even if the nominal horizon $2^{u^{254000}}$ exceeds the actual length.
[Details of the reduction](NOTES.md#comparing-product-lengths) explain
how the original word length pays for every step.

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
the contradiction in [OrbitExclusion](PowerGap/OrbitExclusion.lean).
See [the precise hypotheses](NOTES.md#a-sufficient-estimate-for-a-strict-gain)
for the separation, word horizon and covering assumptions.
The proof has six main steps.

1. [Selection](PowerGap/Selection.lean) passes to blocks with no
   inexpensive splitting. The [covering condition](PowerGap/Budget.lean)
   charges for dimension above the minimum rank on each side. At every
   split it releases the same number of bits, even if the two dimensions
   are very different. [Scalar selection](NOTES.md#scalar-blocks)
   makes the approximately commuting operators close to a scalar
   algebra outside a small exceptional space.
2. A [one-sided code bound](PowerGap/OneSidedCode.lean) finds a pair
   of matrices with an inner product of at least $t^{-19704}$. Its cost is
   at most $d t^{260596}$ bits in dimension $d$ by
   [LinearCode](PowerGap/LinearCode.lean). The
   [selection bound](PowerGap/DensityBudget.lean) leaves
   at least $d t^{260599}$ bits after adjustment. A second code tests the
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
   [rank bound](PowerGap/SlotRank.lean) for projected pair insertions.
   [PathMotion](PowerGap/PathMotion.lean) uses a single allowance for
   repeated reductions along each path of the tensor expansion. Insertions
   lower the tensor order and preserve the allowance. The residual term
   keeps the order and consumes one step. The resulting
   [precision bound](PowerGap/PathTransfer.lean) suffices to compare higher moments.
   [Completing the square](PowerGap/ResidualSquare.lean), followed by a
   [weighted choice of sample](PowerGap/WeightedRows.lean) and an
   [asymmetric moment recursion](PowerGap/AsymmetricMoment.lean), yields a word with
   positive trace and [few approximate commutants](PowerGap/SparseAd.lean).
   [SkewCoefficient](PowerGap/SkewCoefficient.lean) adds the skew
   directions with the signed traces as weights. [JoinedTrace](PowerGap/JoinedTrace.lean)
   and [JoinedLoop](PowerGap/JoinedLoop.lean) keep the sum inside the
   derivative. Its absolute value is at most $16(k+1)(k+2)/d$.
   [JoinedRule](PowerGap/JoinedRule.lean) retains the
   projections in both factors of the long test. Its second moment
   uses $4/d$ in place of $4(r+1)^2/d$, where $r$ is the exceptional
   dimension. [RankAllowance](PowerGap/RankAllowance.lean)
   permits $4(r+1)^2/d$ to be as large as $t^{40000}$ for the first trace.
   [ShieldedJoint](PowerGap/ShieldedJoint.lean) chooses one
   word at two accuracies. The first trace has error at most
   $2t^{-40810}$. The projected test through order $t^{98800}$ uses
   $t^{-2}$ in each weighted row. [ScreenRead](PowerGap/ScreenRead.lean)
   compares the two recurrences only as far as the current induction
   requires. [LocalRecursion](PowerGap/LocalRecursion.lean) propagates
   these bounds with error parameter $2/t$.
   For the [small-ball argument](NOTES.md#counting-in-a-small-ball),
   [JointOrbit](PowerGap/JointOrbit.lean) first assigns conjugators to
   cells according to their conjugates. Within a cell, the same trace
   estimate that gives a small approximate centralizer also saves on
   the exceptional rows and columns at the fine scale.
   [EdgeMass](PowerGap/EdgeMass.lean) and [JointCut](PowerGap/JointCut.lean)
   give the dimension bound. [FiberCells](PowerGap/FiberCells.lean)
   ensures that the centers of the coarse net obey the same conjugacy
   test as the points they cover.
   The covariance estimate uses
   [five colors](PowerGap/Paint.lean). [PaintVariance](PowerGap/PaintVariance.lean)
   and [PaintEnergy](PowerGap/PaintEnergy.lean) find five partial sums
   acting almost equally on a common eigenvector.
   [FifthProduct](PowerGap/FifthProduct.lean) passes to their product.
   The [partial transpose](PowerGap/FiveCap.lean) costs one dimension
   factor for the entire product. [PaintPair](PowerGap/PaintPair.lean)
   controls the variance for pairs sharing one position.
   [TripleIntersections](PowerGap/TripleIntersections.lean) and
   [QuadruplePurity](PowerGap/QuadruplePurity.lean) estimate the
   third and fourth terms separately.
   [SeparateLists](PowerGap/SeparateLists.lean) combines the variance
   bound with the padded energy estimate.
   [ScaledPair](PowerGap/ScaledPair.lean) and
   [FifthScale](PowerGap/FifthScale.lean) allow a factor
   $t^{300000}/d$ in the initial error. After the covariance is
   scaled by $d$, the squared error is still proportional to $d$.
   [TurnCut](PowerGap/TurnCut.lean) leaves a projection $P$
   of rank $k$ with $k t^{500}\le d$.
   [TurnLaw](PowerGap/TurnLaw.lean) and
   [RetentionBudget](PowerGap/RetentionBudget.lean) give short
   rotations of the tests. Multiplying the corresponding projections
   reduces the squared Hilbert–Schmidt norm by a factor $t^{480}$
   at each step in the inductive bound.
   [TurnSpectrum](PowerGap/TurnSpectrum.lean) cuts the resulting
   product after fifty steps. Its retained rank $b$ satisfies
   $b t^{23992}\le d$.
   [TurnCover](PowerGap/TurnCover.lean) and
   [NoSample](PowerGap/NoSample.lean) bound the total cost by
   $50dt^{260525}+21 b^2<dt^{260599}$ bits.
3. A [signed conjugation](PowerGap/SignedConjugation.lean) takes
   $X$ or $X^{-1}$ with equal probability and conjugates by a draw
   from the design. This makes the [mean displacement](PowerGap/SignedDrift.lean)
   quadratic in the radius. [AccumulatedError](PowerGap/AccumulatedError.lean)
   controls the nonlinear error in a product of independent draws.
   The [packing argument](NOTES.md#increasing-separation-by-signed-products)
   amplifies separation from $t^{-20000}$ to $t^{-100}$ at polynomial cost
   in word length.
4. [LargeOrbit](PowerGap/LargeOrbit.lean) supplies many separated
   conjugates with a common positive trace. For two independent uniform
   conjugates $X,Y$, [MiddleLetter](PowerGap/MiddleLetter.lean) chooses
   a short $U$ and [PairMatching](PowerGap/PairMatching.lean) groups
   pairs by rounding $XUY^{-1}$ to a fixed net. The first coordinate
   determines the second in each group.
5. The [conditional mean estimate](PowerGap/MeanAscent.lean) increases
   the squared norm $a$ of the mean. The ratio $a/(1-a)$ grows by a
   factor of at least $1.999$ per step. [ScoreIteration](PowerGap/ScoreIteration.lean)
   applies this to subsets of the same family with the same covering set.
   If the initial trace is at least $t^{-e}$, one run either
   contradicts the [variance bound](PowerGap/CoarseCeiling.lean)
   or yields a family with a larger mean. In the latter case
   [HigherWord](PowerGap/HigherWord.lean) uses a squared graph
   determinant to extract a word with trace at least $t^{-(e-1)}$.
6. [RestartLength](PowerGap/RestartLength.lean) checks that this word
   fits before the next interval. The
   [induction](PowerGap/TwoAscents.lean) starts at $e=39450$
   and reserves a fresh net for each count. Once $2e+201\le59186$,
   the [terminal calculation](PowerGap/SecondAscent.lean) ends the proof.

[Details of the final count](NOTES.md#conditional-means) include the
exact number of steps, the error terms and the cardinality calculation.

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
