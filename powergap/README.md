# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{3000000}{1536000}=2+\frac{61}{64}.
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

Put $q=10000$, $D=3000000$, $E=1536000$, and $H=1536000$.
Put $Q=6000001+2^{2^{4070}}$ and $T_*=Q$. The definitions
are in [DivisorScale](PowerGap/DivisorScale.lean) and
[ExactPacking](PowerGap/ExactPacking.lean). At each integer $t\ge T_*$
the rotation theorem has dimension bound $t^D$, word horizon $2^{t^H}$
and packing bound $2^{t^{D+E}}$.

[LocalPrior](PowerGap/LocalPrior.lean) states the estimate for
arbitrary centers. Let $T\ge Q$, $u\ge T$ and $P=2^{T^{1535998}}$.
In dimension at most $T^{3000000}$ the initial and final counts
in bits are $u^{4536000}$ and $u^{4536004}$. The
[change of scale](NOTES.md#comparing-product-lengths)
gives the required estimate with the separated centers supplied by
the group action.

Set

$$
K=q^{D/E},\quad m_i=M q^i,\quad L_i=2^{m_i},\quad k_i=\lfloor K^i\rfloor.
$$

The hypothesis $|S^{2L_i^{5021}}|< L_i^{k_i}$ gives a short chain with
witnesses in $S^{2L_i^{5020}}$. The starting parameters and coefficient
are explicit in [ExactPacking](PowerGap/ExactPacking.lean).

$$
N=2\cdot10^9+T_*^D,\quad M=4N^2,\quad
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

1. [ConvexSelection](PowerGap/ConvexSelection.lean) chooses a block
   with no cheap splitting. [RankDepth](PowerGap/RankDepth.lean)
   bounds the number of splits when the minimum dimension varies.
   [LongerChoice](PowerGap/LongerChoice.lean) runs a second selection
   if the first one ends in dimension at most $u^{1872500}$.
   [RankExpense](PowerGap/RankExpense.lean) pays for passing to
   a real, complex or quaternionic scalar algebra.
2. [SampleCost](PowerGap/SampleCost.lean) starts the tensor estimate
   at low orders. [TwiceReturn](PowerGap/TwiceReturn.lean) removes
   concentrated directions twice. [TierRemoval](PowerGap/TierRemoval.lean)
   bounds projected covariances by pair contractions.
   [GramBulk](PowerGap/GramBulk.lean) averages over the first slot
   of the pair.
   [DiagonalPiece](PowerGap/DiagonalPiece.lean) and
   [DiagonalSum](PowerGap/DiagonalSum.lean) retain the exceptional
   projection for every remainder. [TierRange](PowerGap/TierRange.lean) checks
   the resulting variance bound and [TierInduction](PowerGap/TierInduction.lean)
   excludes flat harmonic tensors through the order selected by
   [SamplingBands](PowerGap/SamplingBands.lean).
3. [AdaptiveStop](PowerGap/AdaptiveStop.lean) handles a large scalar trace
   by iterating on its deficit. [DiscRegular](PowerGap/DiscRegular.lean)
   and [DiscAdvance](PowerGap/DiscAdvance.lean) control moments along
   most radii of the unit disc. [DiscHankel](PowerGap/DiscHankel.lean)
   bounds a first moment over phases.
   [DiscReturnEnergy](PowerGap/DiscReturnEnergy.lean) and
   [DiscReturnCancel](PowerGap/DiscReturnCancel.lean) bound the contribution
   of the exceptional phases by a first-return calculation.
   [DiscPowers](PowerGap/DiscPowers.lean)
   combines this with a short initial estimate to bound the sum of
   squared traces. [GraphCluster](PowerGap/GraphCluster.lean)
   uses the exterior product of a graph to handle nearly involutory
   relative rotations after aligning the phases.
4. [OpeningSafe](PowerGap/OpeningSafe.lean) gives a stronger dimension
   bound under the preliminary trace restriction. This pays for a
   short interval in [OpeningWindow](PowerGap/OpeningWindow.lean).
   [OrderDetector](PowerGap/OrderDetector.lean) interpolates on
   tuples of eigenvalue ratios. [SymmetricDegree](PowerGap/SymmetricDegree.lean)
   expresses the permutation average in power sums without increasing
   its degree. [OpeningFamily](PowerGap/OpeningFamily.lean) applies
   this test with the dimension of the actual block. [WeightedWord](PowerGap/WeightedWord.lean) chooses a
   power with a [bound on the squared traces up to a cutoff](PowerGap/PowerClipped.lean).
   The [shorter packing theorem](PowerGap/ShorterOrbitExclusion.lean)
   repeats the argument at a smaller scale. Four other instances give different choices of length and density.
   All five use [IntervalOrbitExclusion](PowerGap/IntervalOrbitExclusion.lean). [WindowPayments](PowerGap/WindowPayments.lean)
   applies it to the spectral subspaces of this power.
   [OpeningAscent](PowerGap/OpeningAscent.lean) supplies the word for
   the next interval.
5. [GapRank](PowerGap/GapRank.lean) and [GapWindow](PowerGap/GapWindow.lean)
   repeat the dimension and net estimates at the current trace.
   [ArcWindow](PowerGap/ArcWindow.lean) counts at a fixed resolution
   and [ArcNet](PowerGap/ArcNet.lean) records one extra scalar.
   The choice at the last interval is in [AtWindow](PowerGap/AtWindow.lean).
   In ordinary nonterminal intervals the cutoff is $e=2206000$.
   Below the cutoff, [GapImages](PowerGap/GapImages.lean)
   bounds the dimension needed for the rank test in each conjugacy cell.
   Above it, [PlaneCommon](PowerGap/PlaneCommon.lean) gives one large
   space on which the conjugators nearly commute with the chosen word.
   [SummandChunks](PowerGap/SummandChunks.lean) and
   [SummandCorrection](PowerGap/SummandCorrection.lean) produce
   genuine rotations on smaller summands.
   [PaymentChoices](PowerGap/PaymentChoices.lean) and
   [LocalChunkAll](PowerGap/LocalChunkAll.lean) give the bound on each
   summand separately, using the shorter packing theorem in every case.
   [KernelLeaf](PowerGap/KernelLeaf.lean) produces words close to the
   identity on one summand. [KernelUnion](PowerGap/KernelUnion.lean)
   combines these families by commutators. This gives
   [SummandHigh](PowerGap/SummandHigh.lean).
   [StairLetters](PowerGap/StairLetters.lean) amplifies separation
   in several steps. [ArcPath](PowerGap/ArcPath.lean) grows the squared
   norm of the projected mean, and [RayConflict](PowerGap/RayConflict.lean)
   uses the result to force the next word.
6. [TwoAscents](PowerGap/TwoAscents.lean) passes a single word with
   improved trace and controlled higher moments to the next interval.
   Every count uses the original family again. The proof needs the length
   for all the intervals, but pays for each restriction of a family
   only within its own interval. At the final trace threshold the
   conditional mean violates the variance bound.
   The preliminary step can be repeated. [BridgeMean](PowerGap/BridgeMean.lean)
   and [BridgeRamsey](PowerGap/BridgeRamsey.lean) extract a large family
   with pairwise positive correlation. [BridgeResonance](PowerGap/BridgeResonance.lean)
   and [BridgeStart](PowerGap/BridgeStart.lean) turn a pair into a new
   word. [BridgeAdvance](PowerGap/BridgeAdvance.lean) controls the total length.
   In the last interval [FixedOrbit](PowerGap/FixedOrbit.lean) suffices for $e<2329500$.
   In higher dimensions [BulkIndependent](PowerGap/BulkIndependent.lean) bounds the
   number of directions outside groups of small spectral components.
   [TermChain](PowerGap/TermChain.lean) applies the shorter packing estimate
   to two families of subspaces with separate dimension bounds.
   [TermFees](PowerGap/TermFees.lean) checks the two costs.
   [TermOrbit](PowerGap/TermOrbit.lean) gives the resulting count.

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
