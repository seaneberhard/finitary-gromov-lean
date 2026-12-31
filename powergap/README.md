# PowerGap

> [!IMPORTANT]
> **Verification branch · Fresh kernel replay pending.** The Lean 4.36.0 build and axiom audit passed. This branch contains a candidate proof. The [last verified result](https://github.com/seaneberhard/finitary-gromov-lean/tree/611c4f294055034aa5809372280baa459969198e) gives every fixed exponent below four. See [how to run the check](../VERIFICATION.md#independent-check).

The [main theorem](PowerGap/BeyondFour.lean) is Theorem 1.6 of
the [paper](../paper/growth-gap.pdf#page=4). Both growth
certificates hold on the interval

$$
0<\alpha\le4+10^{-7}.
$$

`Growth.BeyondFour.interval` chooses two positive constants
before the exponent, group, finite generating set and real radii.
[CommonEstimates.Bounds](PowerGap/BeyondBounds.lean) collects
the absolute and complete relative certificates, the two strict
lower bounds between balls and the diameter estimates. In the
namespace `Growth.BeyondFour` there are also

* `endpoint` for the two certificates at $\lambda=4+10^{-7}$,
* `relative_diameter` for the bound on $\log\Delta$ in terms of
  $\log(|G|/|A|)$ when $\Delta>2$. The exponent in this upper
  bound is $1/\lambda<1/4$.

Start at [Passing four](#passing-four) for a guide to the new
argument. [Finite groups](#finite-groups) explains the extension to
anabelian groups and the two parameters for general finite groups.
The [earlier iteration](PowerGap/UniformAssemble.lean)
in the namespace `Growth.Uniform` supplies the packing inputs.
It also gives separate growth theorems below four.

- `uniform_rate` gives a common exponent $4-\varepsilon(x)$ at large
  scales, where $\varepsilon(x)\to0$ is positive and nonincreasing.
  See [UniformBelow](PowerGap/UniformBelow.lean) for `SharedRate`.
- `common_diameter_rate` gives the corresponding inverse bound for
  nonabelian finite simple groups. See [UniformIndex](PowerGap/UniformIndex.lean)
  for `DiameterRate.marked` with denominator $|B_A(r)|$ and
  `DiameterRate.diameter` with denominator $|A|$.

The [explicit bound](PowerGap/Main.lean) gives a starting point at

$$
\alpha_{\ast}=\frac{15}{4}.
$$

`certified_upto` proves the three conclusions of
[Certificate](PowerGap/Certificate.lean) with a single absolute
$c>0$ for all $0<\alpha\le\alpha_{\ast}$. `certified_endpoint`
specializes to the explicit exponent and `endpoint_diameter` bounds the
Cayley diameter. The namespace is `BGT.Gap.Power`.

For the [finite-group extension](#finite-groups) see also
[FiniteEndpoint](PowerGap/FiniteEndpoint.lean) and
[NormalEndpoint](PowerGap/NormalEndpoint.lean).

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
* [RatioDiameterConsequences](PowerGap/RatioDiameterConsequences.lean) gives
  the bound in terms of $\log(|G|/|A|)$, both versions with a cutoff of two
  for arbitrary diameters, and the comparison with every positive power of
  $|G|/|B_A(1)|$. The specialization to the explicit exponent with denominator $|A|$
  is `endpoint_relative_diameter` in [Main](PowerGap/Main.lean).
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
| Preliminary bounds | [OrbitExclusion](PowerGap/OrbitExclusion.lean), [PriorPacking](PowerGap/PriorPacking.lean), [PaceOrbitExclusion](PowerGap/PaceOrbitExclusion.lean) | Covers of products control the number of separated letters on smaller spaces. |
| Rotations | [CapPacking](PowerGap/CapPacking.lean), [RampPacking](PowerGap/RampPacking.lean), [RisePacking](PowerGap/RisePacking.lean), [StridePacking](PowerGap/StridePacking.lean), [PairedPacking](PowerGap/PairedPacking.lean), [CrossingPacking](PowerGap/CrossingPacking.lean), [CadencePacking](PowerGap/CadencePacking.lean), [ExactPacking](PowerGap/ExactPacking.lean) | The rotation estimate has $D/E=11/4$ and $H=E$. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Fractional](PowerGap/Fractional.lean), [TightRound](PowerGap/TightRound.lean) | Round each dimension separately to retain the full power saving. |
| Real radii | [Slots](PowerGap/Slots.lean), [FractionalExchange](PowerGap/FractionalExchange.lean), [DimensionTransfer](PowerGap/DimensionTransfer.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

For the explicit estimate put $q=10000$, $D=74767000$, $E=H=27188000$,
$T_{\mathrm{loc}}=2^{2^{100000}}$ and $T_*=T_{\mathrm{loc}}^{167587200}$.
The cutoff in [RampFloor](PowerGap/RampFloor.lean) takes the maximum
of $2\cdot10^9$, the two input parameters, the divisor scale,
$2^{10^{160}}$ and $T_{\mathrm{loc}}$. This maximum equals
$T_{\mathrm{loc}}$. The changes of base in
[CapPrior](PowerGap/CapPrior.lean), [RampPrior](PowerGap/RampPrior.lean),
[RisePrior](PowerGap/RisePrior.lean), [StridePrior](PowerGap/StridePrior.lean),
[PairedPrior](PowerGap/PairedPrior.lean) and [CrossingPrior](PowerGap/CrossingPrior.lean)
raise the cutoff successively to the powers $22$, $23$, $23$, $24$, $24$ and $25$.
See [CadenceFloor](PowerGap/CadenceFloor.lean). At each integer $t\ge T_*$
the rotation theorem has dimension bound $t^D$, word horizon $2^{t^H}$
and packing bound $2^{t^{D+E}}$.

To see where the exponent comes from, put $N=t^E$. Since $H=E$ and
$D/E=11/4$, the word horizon is $2^N$, the dimension bound is $N^{11/4}$
and the packing bound is $2^{N^{15/4}}$. The transfer to group growth
uses the exponent $1+D/E=15/4$. Lean checks the arithmetic in
[ExactPacking](PowerGap/ExactPacking.lean#L51-L64).

For the precise quantifiers see [RotationPacking](PowerGap/Rotations.lean).
The letters are $1/2000$-separated orthogonal maps. Products through
the word horizon $p$ are covered at operator radius $p^{-100}$ by at
most $2^{(t^D)^2}$ endomorphisms separated at $1/1000$. The packing bound
is strict.

Set

$$
K=q^{D/E},\quad m_i=M q^i,\quad L_i=2^{m_i},\quad k_i=\lfloor K^i\rfloor.
$$

The hypothesis $|S^{2L_i^{5021}}|< L_i^{k_i}$ gives a short chain with
witnesses in $S^{2L_i^{5020}}$. The starting parameters and coefficient
are explicit in [ExactPacking](PowerGap/ExactPacking.lean).

$$
N=2\cdot10^{13}+T_*^D,\quad M=4N^2,\quad
c=\frac{M}{100(10^{10} M)^{\alpha_{\ast}}}.
$$

At the step from $i$ to $i+1$ choose the least $t$ with $Nk_i\le t^D$.
Then $t^D\le 2Nk_i$. From $k_i^E\le q^{iD}$ we get
$t^H\le t^E\le 2Nq^i\le m_i$ and $t^{D+E}\le m_i k_i$.
Thus the same $t$ meets the requirements on the word horizon
and packing number. [WideTransfer](PowerGap/WideTransfer.lean)
gives the exact exponent $1+D/E$ when $1\le H\le E\le D\le3E$
and the corresponding rotation estimate holds for all integers
$t\ge T$, with $T\ge 2D+1$ and $N=2\cdot10^{13}+T^D$.
In fact $k_{i+1}\le2q^3 k_i$ and $4(2k_{i+1}+4)\le Nk_i$.
The [relative transfer](PowerGap/RatioGeometric.lean) also uses
$1+D/E\ge51/25$. Its polynomial error bounds are in
[RatioCharge](PowerGap/RatioCharge.lean) and
[RatioPolynomial](PowerGap/RatioPolynomial.lean).
The matrix estimate at $D/E=3$ remains open for general rotations.
The group argument in [Passing four](#passing-four) uses additional
information about the labels.

## The rotation bound

Section 24 of the [paper](../paper/growth-gap.pdf) supplies two
preliminary bounds on products. In dimension at most $T^{3000000}$
and with word length $2^{T^{1506598}}$, take any $u\ge T\ge Q$.
The initial and final counts in bits are $u^{4506600}$ and
$u^{4506604}$, respectively. This version allows arbitrary centers.
[PriorPacking](PowerGap/PriorPacking.lean) proves this statement
and its [separated-center consequence](NOTES.md#comparing-product-lengths).
The second preliminary bound we need is row C1 below.
[LocalPrior](PowerGap/LocalPrior.lean) and
[FixedScales](PowerGap/FixedScales.lean) separate the word length from
the scale used to count centers. For the preliminary argument this leaves
two tasks. First find a block of large enough dimension. Then count
how many rotations can act on that block.

1. [SmallInitial](PowerGap/SmallInitial.lean) uses C1 below when the
   initial dimension is at most $u^{2694900}$. Otherwise
   [RankSchedule](PowerGap/RankSchedule.lean) and
   [ReserveExpansion](PowerGap/ReserveExpansion.lean) give the four
   cases in the [selection argument](NOTES.md#comparing-product-lengths).
   A further selection on a small block uses some of the remaining
   precision. At the last selection a count of the available digits
   forces a lower bound on the dimension.
2. [SpreadLetters](PowerGap/SpreadLetters.lean) amplifies the separation.
   [TurnBands](PowerGap/TurnBands.lean) and
   [TurnPrice](PowerGap/TurnPrice.lean) control the rank and cost of
   the tensor test. [OpeningFamily](PowerGap/OpeningFamily.lean) starts
   the trace argument. [BridgeAdvance](PowerGap/BridgeAdvance.lean)
   carries the improved trace to a new preliminary interval.
3. [WindowPayments](PowerGap/WindowPayments.lean) chooses a shorter
   estimate for the selected summands. [KernelLeaf](PowerGap/KernelLeaf.lean)
   passes to a large family with small displacements on one summand.
   [KernelUnion](PowerGap/KernelUnion.lean) combines the restrictions
   on a tree. [TermFees](PowerGap/TermFees.lean) uses two estimates
   at termination. [BulkStrong](PowerGap/BulkStrong.lean) and
   [BulkIndependent](PowerGap/BulkIndependent.lean) use the smaller
   rank fraction when the dimension is large.
   [AscentCost](PowerGap/AscentCost.lean) gives an
   integer number of conditioning steps with sufficient gain and
   [SecondAscent](PowerGap/SecondAscent.lean) supplies the contradiction.

For each row below the dimension is at most $T^{2999941}$ and $u\ge T$.
The assertion for a sufficiently large starting parameter $T$ uses
words through length $2^{T^F}$ and a fine cover with at most
$2^{u^{C_0}}$ centers. It bounds the size of the separated family
strictly by $2^{u^{A_0}}$. The parameter $u$ can grow while the
length stays fixed. The links lead to the Lean modules excluding
the corresponding configurations.

| Row | Estimate | $F$ | $A_0$ | $C_0$ |
| --- | --- | ---: | ---: | ---: |
| A1 | [Fine](PowerGap/FineOrbitExclusion.lean) | 327500 | 5734940 | 5735004 |
| A2 | [Thin](PowerGap/ThinOrbitExclusion.lean) | 290500 | 5767940 | 5768004 |
| B1 | [Compact](PowerGap/CompactOrbitExclusion.lean) | 622250 | 5431690 | 5431754 |
| B2 | [Brief](PowerGap/BriefOrbitExclusion.lean) | 584400 | 5461990 | 5462054 |
| B3 | [Brisk](PowerGap/BriskOrbitExclusion.lean) | 548620 | 5498240 | 5498304 |
| B4 | [Quick](PowerGap/QuickOrbitExclusion.lean) | 517720 | 5525520 | 5525584 |
| B5 | [Swift](PowerGap/SwiftOrbitExclusion.lean) | 495500 | 5574940 | 5575004 |
| C1 | [Pace](PowerGap/PaceOrbitExclusion.lean) | 1013300 | 5014584 | 5014624 |
| C2 | [Shorter](PowerGap/ShorterOrbitExclusion.lean) | 1002400 | 5046961 | 5047004 |
| C3 | [Closing](PowerGap/ClosingOrbitExclusion.lean) | 988100 | 5063958 | 5064004 |
| C4 | [Narrow](PowerGap/NarrowOrbitExclusion.lean) | 966900 | 5079955 | 5080004 |
| C5 | [TightEnd](PowerGap/TightEndOrbitExclusion.lean) | 953000 | 5094952 | 5095004 |
| C6 | [Faster](PowerGap/FasterOrbitExclusion.lean) | 943500 | 5109949 | 5110004 |
| C7 | [Succinct](PowerGap/SuccinctOrbitExclusion.lean) | 910960 | 5113996 | 5114054 |
| C8 | [Shifted](PowerGap/ShiftedOrbitExclusion.lean) | 890500 | 5170943 | 5171004 |
| C9 | [Latest](PowerGap/LatestOrbitExclusion.lean) | 874000 | 5229940 | 5230004 |

The first two rows use smaller estimates in dimension at most
$T^{900001}$. Rows B1–B5 use A1 and A2. Rows C1–C9 use the B rows.
In C1 and C7 the initial index grows at half the rate of the
dimension index until it reaches a cap. Both rows apply
[DensityJump](PowerGap/DensityJump.lean) in ordinary intervals.
The extra size of the mesh obtained at that step pays for the larger
charge and the restart, as in [PaceAdaptiveSquare](PowerGap/PaceAdaptiveSquare.lean)
and [SuccinctAdaptiveSquare](PowerGap/SuccinctAdaptiveSquare.lean).
In C1 and C7 the second terminal estimate also uses the improved
rank fraction. See [PaceTermFill](PowerGap/PaceTermFill.lean) and
[SuccinctTermFill](PowerGap/SuccinctTermFill.lean).
Within the C rows, C9 is proved first. Each earlier row uses the next
one for small dimensions. This order avoids any appeal to the
outer theorem. [FineShadow](PowerGap/FineShadow.lean) and
[NestedScale](PowerGap/NestedScale.lean) give examples of how a
shorter estimate is rescaled.

## Crossing three

Sections 25–67 of the [paper](../paper/growth-gap.pdf) use the two
preceding bounds on smaller spaces. The inputs are available in
[FrontExact](PowerGap/FrontExact.lean).

1. [FrontProfile](PowerGap/FrontProfile.lean) checks how to rescale
   the product estimates. A small summand can have dimension as large
   as $t^{54000000}$. A quadratic record on that summand would cost
   $t^{108000000}$ entries, exceeding the first stage’s budget of $t^{85448000}$
   bits. The product estimate at the smallest scale costs at most
   $2t^{81118818}$ bits per small summand. There are at most
   $t^{4325000}$ summands, so even after the losses from marking and
   averaging, the total fits the original budget. Section 28 gives the
   calculation.
2. [FrontFieldCase](PowerGap/FrontFieldCase.lean) reduces a counterexample
   to a family with a real, complex or quaternionic scalar action.
   [FrontFieldData](PowerGap/FrontFieldData.lean) specifies which properties
   persist under restriction. Low-order tensor tests give approximate
   symmetry of moments, and [FrontTwirlEnd](PowerGap/FrontTwirlEnd.lean)
   supplies an averaging law and a large projection.
3. [FrontGridEnd](PowerGap/FrontGridEnd.lean) counts separated conjugates
   at two word lengths. The exceptional spectral bands must occupy
   at most $10^{-24}$ of the dimension. The trace used in the averaging
   argument is taken on a projection, while the count uses the entire space.
4. [FrontSelectBoost](PowerGap/FrontSelectBoost.lean) and
   [FrontSpreadEnd](PowerGap/FrontSpreadEnd.lean) retain the projected
   trace and supply the required spectral spreading. The key bounds are
   [the mass at exceptional phases](PowerGap/FrontPeakMass.lean)
   and [the resulting rank estimate](PowerGap/FrontPeakLight.lean).
   [FrontFieldEnd](PowerGap/FrontFieldEnd.lean) rules out the family.
5. [FrontPackingEnd](PowerGap/FrontPackingEnd.lean) completes this
   argument in dimension up to $t^{58260000}$, giving a ratio of
   $15/7$. This is the input for a second choice of block in Section 57.
   A complement of dimension up to $t^{58260000}$ may now require its own
   subdivision. [FrontGate](PowerGap/FrontGate.lean) keeps track of an
   intermediate set of coordinates. [FrontGateHalt](PowerGap/FrontGateHalt.lean)
   applies the transfer estimate twice. The total number of small
   summands is at most $t^{5878601}$ in the new dimension
   $t^{59813600}$. The initial budget has risen to $t^{87001600}$.
6. [FrontTwinHit](PowerGap/FrontTwinHit.lean) and
   [FrontTwinReduce](PowerGap/FrontTwinReduce.lean) now give two
   alternatives. The first is ruled out by the preceding argument.
   For the second we need a trace estimate in dimension as large as
   $t^{59813600}$. [FrontUpperGridEnd](PowerGap/FrontUpperGridEnd.lean)
   checks three conjugate counts on the same projection. The longest
   test is used once, to improve the weakest trace. See
   [FrontUpperSelectEnd](PowerGap/FrontUpperSelectEnd.lean) and
   [FrontUpperPowerEnd](PowerGap/FrontUpperPowerEnd.lean) for the
   iteration. [FrontUpperFieldEnd](PowerGap/FrontUpperFieldEnd.lean)
   excludes this second alternative.
7. [FrontTwinPacking](PowerGap/FrontTwinPacking.lean) completes the
   case of ratio $11/5$. Section 60 adds another dimension range.
   [FrontQuietPath](PowerGap/FrontQuietPath.lean) records successive
   sets of coordinates and [FrontQuietCount](PowerGap/FrontQuietCount.lean)
   bounds the number of separated products. At the third scale
   $t^{61173000}$ there are at most $t^{7238002}$ summands and the
   budget is $t^{88361000}$ bits. [FrontThirdHit](PowerGap/FrontThirdHit.lean)
   and [FrontThirdReduce](PowerGap/FrontThirdReduce.lean) give the three
   possible block sizes.
8. Section 61 sharpens the tensor estimate for the third block.
   [FrontThirdAcrossChart](PowerGap/FrontThirdAcrossChart.lean) retains
   the squared Hilbert–Schmidt norm $p$ of the input covariance in
   Cauchy–Schwarz. This gives $p^3\le dm$ for the squared norm $m$
   of the output. The fourth-power estimate in the first two ranges
   would lose too much for the rank bound.
9. [FrontThirdGridEnd](PowerGap/FrontThirdGridEnd.lean) supplies three
   conjugate counts. Section 62 combines the iteration in
   [FrontThirdPowerEnd](PowerGap/FrontThirdPowerEnd.lean) with the
   projected trace estimate and spreading proved in
   [FrontThirdArcResult](PowerGap/FrontThirdArcResult.lean).
   [FrontThirdPacking](PowerGap/FrontThirdPacking.lean) completes the
   argument for ratio $9/4$.
10. In Section 63, [FrontFourthMassSlots](PowerGap/FrontFourthMassSlots.lean)
    reduces two marginal bounds by a factor of $\sqrt p$. When the
    norm of the output covariance is small, [FrontFourthMassCut](PowerGap/FrontFourthMassCut.lean)
    and [FrontFourthMassTravel](PowerGap/FrontFourthMassTravel.lean)
    remove its high spectral subspace at a controlled cost in the
    motion estimate. The remaining slices retain at least half the
    energy. [FrontFourthMassSquare](PowerGap/FrontFourthMassSquare.lean)
    gives the squared norm bound $144/(d p^2)$ for the normalized cuts.
11. Section 64 uses six successive coordinate sets at dimension
    $t^{63438669}$. There are at most $t^{9503674}$ summands.
    [FrontSixthFine](PowerGap/FrontSixthFine.lean) rounds the base
    in the cover estimate. [FrontSixthHit](PowerGap/FrontSixthHit.lean)
    and [FrontSixthReduce](PowerGap/FrontSixthReduce.lean) give the six
    possible outcomes. Section 65 uses the improved cut estimate in
    the last three ranges.
12. In Section 66, [FrontSixthGridEnd](PowerGap/FrontSixthGridEnd.lean)
    and [FrontSixthPowerEnd](PowerGap/FrontSixthPowerEnd.lean)
    give the three conjugate counts and the trace iteration for
    the largest range. [FrontSixthPacking](PowerGap/FrontSixthPacking.lean)
    combines the six exclusions, conditional on the two preliminary estimates.
    [FrontExact](PowerGap/FrontExact.lean) supplies both. Section 67
    and [FrontCutoff](PowerGap/FrontCutoff.lean) check the scale
    for this intermediate estimate with $D/E=7/3$.

## Using the estimate on smaller spaces

A projection to a subspace preserves an upper bound on the
covering radius. It can destroy separation of the centers. To
use the six ranges again we strengthen their conclusion to allow
arbitrary endomorphisms as centers.

1. Sections 68–72 prove the local bound in
   [FoldLocal](PowerGap/FoldLocal.lean) and [FoldRecord](PowerGap/FoldRecord.lean).
   A cover of long products limits the number of separated short
   words near a given short word. Sections 73–75 use this first for
   displacement, then for much finer cells in a direct sum.
   [FoldDirect](PowerGap/FoldDirect.lean) treats the free coordinates
   simultaneously. [CapChain](PowerGap/CapChain.lean) pays for one
   more displacement estimate when reaching the last set of coordinates.
2. Section 76 applies this to the six ranges.
   [CapPacking](PowerGap/CapPacking.lean) works with arbitrary
   centers. [CapPrior](PowerGap/CapPrior.lean) rescales the estimate.
   At dimension $t^{3000000}$ the index in the product length
   drops from $1506598$ to $1285715$, and the bit count for the
   letters drops from $u^{4506600}$ to $u^{4285740}$ for $u\ge t$.
3. In Section 77 [RampPrice](PowerGap/RampPrice.lean) applies the
   new estimate to summands of dimension at most $t^{63000000}$.
   [RampSelect](PowerGap/RampSelect.lean) and
   [RampReduce](PowerGap/RampReduce.lean) give five possible
   ranges. Section 78 checks the two rank bounds and moment estimates.
4. In Section 79 the new product length makes the conjugate counts
   fit. In the last range the shortest powers would previously
   have required length index $28057667$, above the available
   $26782370$. The new index is $23944120$. See
   [FrontEleventhGridEnd](PowerGap/FrontEleventhGridEnd.lean),
   [FrontEleventhSquareEnd](PowerGap/FrontEleventhSquareEnd.lean)
   and [FrontEleventhPowerEnd](PowerGap/FrontEleventhPowerEnd.lean).
5. In Section 80 [RampPacking](PowerGap/RampPacking.lean) combines
   the five exclusions. [RampPrior](PowerGap/RampPrior.lean)
   reduces the length and count indices to $1227273$ and
   $4227298$. This pays for summands up to dimension $t^{66000000}$.
6. Section 81 compares several thresholds for the covariance.
   [FrontTwelfthMassFrame](PowerGap/FrontTwelfthMassFrame.lean)
   uses the Gram matrix of the grouped slices to bound the two
   marginal operators. [FrontTwelfthMassDiscard](PowerGap/FrontTwelfthMassDiscard.lean)
   sums the mass between successive thresholds.
   [FrontTwelfthMassScale](PowerGap/FrontTwelfthMassScale.lean)
   proves that some threshold retains enough squared mass.
   For purity greater than $t^{-u}$, the index for the squared
   norm bound of the normalized cuts drops from $2u$ to
   $3\lceil u/2\rceil$. In the sixteenth range $u=14331880$.
   The two indices are $28663760$ and $21497820$ with
   $26732120$ available.
7. Section 82 uses [RiseSelect](PowerGap/RiseSelect.lean) and
   [RiseReduce](PowerGap/RiseReduce.lean) to give five more
   ranges. Sections 83–84 check the rank, moments and trace
   estimates. See [FrontSixteenthMassEnd](PowerGap/FrontSixteenthMassEnd.lean),
   [FrontSixteenthRootLaw](PowerGap/FrontSixteenthRootLaw.lean),
   [FrontSixteenthGridEnd](PowerGap/FrontSixteenthGridEnd.lean)
   and [FrontSixteenthPowerEnd](PowerGap/FrontSixteenthPowerEnd.lean).
8. In Section 85 [RisePacking](PowerGap/RisePacking.lean) combines
   these exclusions. [RisePrior](PowerGap/RisePrior.lean) reduces
   the length and count indices to $1195220$ and $4195244$.
   [StrideSelect](PowerGap/StrideSelect.lean) and
   [StrideReduce](PowerGap/StrideReduce.lean) yield five more ranges.
9. Sections 86–87 shorten the intervals used for averaging.
   In the twenty-first range the log of the available word length
   is $t^{26980050}$ in base two. With the previous index $1000000$
   for the length of a comparison, $t^{26697050}$ tests would
   require precision beyond this range. The
   [two short laws](PowerGap/FrontTwentyFirstWindowPair.lean)
   and [conjugate estimate](PowerGap/FrontTwentyFirstTraceEnd.lean)
   allow the index $240000$. The cost index is now
   $240000+26697050+2=26937052$. See also the
   [scalar test](PowerGap/FrontTwentyFirstDetectRebase.lean)
   and the [iteration](PowerGap/FrontTwentyFirstPowerEnd.lean).
10. In Section 88 [StridePacking](PowerGap/StridePacking.lean) combines
    these exclusions. [StridePrior](PowerGap/StridePrior.lean) gives
    indices $1176471$ and $4176495$. We get five more choices in
    [PairedSelect](PowerGap/PairedSelect.lean) and
    [PairedReduce](PowerGap/PairedReduce.lean).
11. Section 89 separates the order $t^{9900000}$ used for
    [spreading](PowerGap/FrontTwentySixthArcResult.lean) from the
    longer interval $1\le j\le t^{12740000}$ used to exclude
    approximate scalar powers. In the last range the new test must
    have cost at most $d t^w$ bits with $w+16896000<27187900$.
    The previous test would have required $w>12740000$.
12. Section 90 [chooses a second interval](PowerGap/FrontTwentySixthWindowPair.lean).
    By [averaging twice](PowerGap/FrontTwentySixthLateScreen.lean)
    and [cutting once](PowerGap/FrontTwentySixthStrongLaw.lean)
    we find one large projection nearly invariant to two different
    accuracies. Spreading bounds [two projected traces](PowerGap/FrontTwentySixthQuietBoth.lean).
13. Section 91 constructs the polynomial in
    [FrontProjected](PowerGap/FrontProjected.lean). The bound on
    the traces before the first return controls the maximum multiplicity
    of a rounded phase. This lowers the number of disjoint blocks
    of eigenvalues needed in the polynomial. Section 92 applies it
    to the compression of a relative word. The
    [resulting test](PowerGap/FrontTwentySixthRenewal.lean) has
    $w=10010104$, enough for the [iteration](PowerGap/FrontTwentySixthPowerEnd.lean).
14. Section 93 combines the exclusions in [PairedPacking](PowerGap/PairedPacking.lean).
    [PairedPrior](PowerGap/PairedPrior.lean) gives indices $1153847$ and $4153874$.
    We use [a further change of base](PowerGap/CrossingPrice.lean)
    and select [six more ranges](PowerGap/CrossingSelect.lean).
15. Section 94 uses the third marginal to [bound the contribution of discarded eigenvalues](PowerGap/FrontThirtySecondSharpExpansion.lean).
    This improves the squared norm estimate after
    [normalisation](PowerGap/FrontThirtySecondSharpScale.lean) from a loss
    proportional to $p_0^{-3/2}$ to one proportional to $p_0^{-1}$.
    Section 95 [bounds the energy in the exceptional space](PowerGap/FrontThirtySecondRenewCharge.lean)
    and uses it in [a variance estimate](PowerGap/FrontThirtySecondRenewClose.lean).
16. Section 96 constructs a polynomial that interpolates Taylor data
    on [overlapping grids of roots of unity](PowerGap/GridJetTopPerturb.lean).
    Section 97 averages over [distinct indices](PowerGap/GridJetTopDouble.lean)
    and truncates a series for the inverse to get a
    [polynomial on contractions](PowerGap/GridJetSeriesFlat.lean).
17. Section 98 [iterates the trace estimate at the longer scale](PowerGap/FrontThirtySecondTailEnd.lean).
    This gives [the trace bounds](PowerGap/FrontThirtySecondQuietBoth.lean)
    needed for the polynomial test. In Section 99 the
    [test](PowerGap/GridJetEnd.lean) excludes returns through
    $t^{14985000}$ at a cost of $d t^{7519608}$ bits. This
    permits [renewal](PowerGap/FrontThirtySecondRenewal.lean)
    even at the first step in the [thirty-second range](PowerGap/FrontThirtySecondPowerEnd.lean).
18. Section 100 combines the exclusions in [CrossingPacking](PowerGap/CrossingPacking.lean).
    [CrossingPrior](PowerGap/CrossingPrior.lean) supplies indices
    $1111112$ and $4111134$. Apply the [new grid estimate](PowerGap/CadencePrice.lean)
    in [four more ranges](PowerGap/CadenceSelect.lean).
19. Section 101 controls the projected trace against
    [a commuting rotation](PowerGap/FrontThirtySixthFieldEnd.lean#L612).
    We obtain [two bounds](PowerGap/FrontThirtySixthFieldEnd.lean#L829) according
    to the first return order. Section 102 [counts the exceptional powers](PowerGap/FourierPadCycle.lean)
    and [corrects their Fourier coefficients](PowerGap/FourierPadComplete.lean)
    by enlarging the list of roots of unity.
20. Section 103 multiplies [three polynomial tests](PowerGap/FourierPadTriple.lean).
    This [excludes returns](PowerGap/FourierPadEnd.lean) through $t^{15660000}$
    at a cost of $d t^{6196608}$ bits. We can then [iterate](PowerGap/FrontThirtySixthOrders.lean#L2162)
    in all four ranges. Section 104 combines them in [CadencePacking](PowerGap/CadencePacking.lean).
    [CadenceUpgrade](PowerGap/CadenceUpgrade.lean) gives the separated bound.
    [CadenceEntry](PowerGap/CadenceEntry.lean) supplies the starting scale for
    [ExactPacking](PowerGap/ExactPacking.lean) and [RatioExact](PowerGap/RatioExact.lean).

## The iteration below four

Sections 108–116 use positive integers $u,v$ with $u\ge50000$ and
$8u\le v\le u^2$. Set $E=220000v$ and $b=220000u$. The implication
between arbitrary-center covering estimates is

$$
\mathsf P(E,3E-2b)\quad\Longrightarrow\quad\mathsf P(E,3E-b).
$$

[UniformBasis](PowerGap/UniformBasis.lean) defines the covering
property and [UniformDirect](PowerGap/UniformDirect.lean) reduces
the step to estimates on the selected block.
[UniformOrbit](PowerGap/UniformOrbit.lean) and
[CadenceExact](PowerGap/CadenceExact.lean) give the inputs from the
earlier argument.

1. [UniformScale](PowerGap/UniformScale.lean) gives the integer
   iteration. [UniformAdaptive](PowerGap/UniformAdaptive.lean) tracks
   the changes of scale. Rescaling both original indices by a common
   integer lets us keep $v$ fixed and halve $u$ in successive steps.
2. [UniformSelected](PowerGap/UniformSelected.lean),
   [UniformSlots](PowerGap/UniformSlots.lean) and
   [UniformProbes](PowerGap/UniformProbes.lean) select the block and
   give the precision and moments for the two averaging laws.
3. [UniformRemoval](PowerGap/UniformRemoval.lean) and
   [UniformWeight](PowerGap/UniformWeight.lean) bound the losses
   from removing subspaces and choosing the second averaging interval.
   [UniformScreen](PowerGap/UniformScreen.lean) and
   [UniformAscent](PowerGap/UniformAscent.lean) control powers and
   the repeated trace test.
4. [UniformDigit](PowerGap/UniformDigit.lean) and
   [UniformTests](PowerGap/UniformTests.lean) adapt the polynomial
   tests. [UniformDetector](PowerGap/UniformDetector.lean) deals
   with large Fourier coefficients.
   [UniformConclusion](PowerGap/UniformConclusion.lean) closes
   the descents. The result `single_holds` supplies the last input
   to `cover_step` in [UniformAssemble](PowerGap/UniformAssemble.lean).
5. For each $m\ge0$ fix $v=8\cdot2^m u$ with $u$ sufficiently large
   and divisible by $6797$. The input ratio $1+D/E$ starts at $15/4$.
   After $m+1$ applications the ratio is $4-1/(8\cdot2^m)$.
   [UniformBelow](PowerGap/UniformBelow.lean) applies the group
   transfer on each interval and then chooses a common rate.
   [UniformIndex](PowerGap/UniformIndex.lean) inverts the relative
   growth estimate in terms of $y=\log(|G|/|B_A(r)|)$.
   The threshold of this iteration can grow with $m$.

## Passing four

Sections 117–137 of the paper prove Theorem 1.6. The proof uses
the earlier packing result with a **fixed** exponent strictly below
four. Its three inputs are `Growth.Uniform.starting_cover`, `cover_step`
and `known`. They are supplied in [BeyondFour](PowerGap/BeyondFour.lean).
The new argument uses more about the group than is available from
a covering estimate for a set of abstract rotations.

### From the group to one marked example

Write $S=B_A(1)$ and $N=\log D$. At the center of the argument
is a one-radius implication. For sufficiently large integer $D$,

$$
100+\log\frac{|S^D|}{|S|}\le(\tfrac12\log D)^{4+10^{-7}}
\quad\Longrightarrow\quad
\text{a series at length }\lfloor D/2\rfloor .
$$

The formal proof uses a stronger criterion with a variable in place
of $\tfrac12\log D$. [BeyondQuotients](PowerGap/BeyondQuotients.lean)
defines `Growth.MinimalVolume.Good` and allows us to decrease
the radius in a quotient while keeping this variable fixed.
[BeyondTransfer](PowerGap/BeyondTransfer.lean) gives the local estimates.
It also proves that in a finite group with $t$ generators, each element
of the derived subgroup is a product of at most
$\lceil16t\log(2|G|)\rceil$ conjugates of generators or their inverses.
This gives a short series when the inner automorphisms are all
induced by short conjugations.

If the criterion fails, we pass to actions by conjugation on
subgroups. Multiplying lifts by the largest fiber of the marking
pays for the denominator. Two nontrivial commuting normal subgroups
would allow the relative logarithmic volume to be approximately
halved in one of the two actions. The descent in
[BeyondDetection](PowerGap/BeyondDetection.lean) and
[BeyondOrbit](PowerGap/BeyondOrbit.lean) stops because
$H/N^3$ decreases by a fixed factor, where $H$ bounds the relative
logarithmic volume with the additive constant 100.
[BeyondProjections](PowerGap/BeyondProjections.lean) gives one word
for many small nearly invariant projections.
[BeyondMarking](PowerGap/BeyondMarking.lean) produces a single marked
group and a local affine model, with the tests used in both parts of
the proof.

### Steering and counting pairs

The first part counts differences of small order. Rotations and
translations are attached to words. Products of words act exactly,
and two short words with the same label in the group act very close
to each other. It is essential that the alphabet on which we make
this count retains enough *different labels*.

* [BeyondAverages](PowerGap/BeyondAverages.lean) and
  [BeyondSteering](PowerGap/BeyondSteering.lean) steer points in a large
  ball into a neighborhood of a subspace. The volume used by a label
  is bounded by counting points in a grid.
* [BeyondFrames](PowerGap/BeyondFrames.lean) and
  [BeyondMultiplicity](PowerGap/BeyondMultiplicity.lean) bound the
  number of independent approximate intertwining maps on the
  directions moved by a word. A replacement word improves all the
  required estimates on a subspace of small codimension.
* [BeyondChoices](PowerGap/BeyondChoices.lean) and
  [BeyondRadii](PowerGap/BeyondRadii.lean) use this for successive
  choices of generators. [BeyondSmoothing](PowerGap/BeyondSmoothing.lean)
  passes from estimates on word balls to estimates on letters.
  [BeyondSplitting](PowerGap/BeyondSplitting.lean) splits large
  subspaces while preserving the rank bounds.
* [BeyondDescent](PowerGap/BeyondDescent.lean) counts reductions of
  the displacement bound, increases in dimension and splits, separately.
  The resulting alphabet $Y$ satisfies
  $\log|S|\le\log|\pi(Y)|+N^{4.06}$. The subspace for steering has
  dimension above $N^{2.98}$ with at most $N^{2.50}$ inactive dimensions.
* [BeyondPhases](PowerGap/BeyondPhases.lean) constructs a positive
  semidefinite kernel from symmetric powers. When a relative word
  has small order, either the kernel makes its contribution
  nonpositive or a large subspace is nearly fixed.
  [BeyondAffinePairs](PowerGap/BeyondAffinePairs.lean) uses the
  steering property to count the latter case. The estimate works
  for vectors assigned to labels **after** passing to a subset.

### Moments on a common space

The second part produces the rotations for testing those same
differences. We choose a common subspace on successive alphabets.
It must both detect short words and support a law whose moments
are nearly unchanged under rotations fixing a small exceptional
space. The comparison is required up to degree $\lfloor N^{.45}\rfloor$.

* [BeyondSpectral](PowerGap/BeyondSpectral.lean) and
  [BeyondSampling](PowerGap/BeyondSampling.lean) estimate the loss in
  simultaneous tests. [BeyondSelection](PowerGap/BeyondSelection.lean)
  and [BeyondCoordinates](PowerGap/BeyondCoordinates.lean) choose a
  spectral space and express its action in coordinates.
* [BeyondNested](PowerGap/BeyondNested.lean) and
  [BeyondTensor](PowerGap/BeyondTensor.lean) retain consecutive projections.
  A discarded term in one projection has a partner in the other.
  Bounding the two together is what makes the error small enough.
* [BeyondRecords](PowerGap/BeyondRecords.lean),
  [BeyondFields](PowerGap/BeyondFields.lean) and
  [BeyondCoding](PowerGap/BeyondCoding.lean) control the cost of
  recording a word after passage to a real, complex or quaternionic
  scalar algebra.
* [BeyondCutoffs](PowerGap/BeyondCutoffs.lean) excludes the exceptional
  tensor first for at most 63 input slots. [BeyondConflict](PowerGap/BeyondConflict.lean)
  uses those tests for small cuts and a weighted sum for the rest.
  The resulting law is constructed in `Growth.MomentConclusion.goal`.

### The last contradiction

[BeyondNormalTests](PowerGap/BeyondNormalTests.lean) puts the
differences and the moment law on a common alphabet.
[BeyondObstruction](PowerGap/BeyondObstruction.lean),
[BeyondMoments](PowerGap/BeyondMoments.lean) and
[BeyondBias](PowerGap/BeyondBias.lean) combine the trace and
conjugacy estimates. [BeyondOrders](PowerGap/BeyondOrders.lean)
finds a difference of large order using a polynomial on the
projected spectrum. [BeyondAmplification](PowerGap/BeyondAmplification.lean)
uses an initial normalized projected trace of absolute value
at least $N^{-1.001}$. Many translated conjugates witness a
large correlation.

The two tests in [BeyondPolarization](PowerGap/BeyondPolarization.lean)
use the **same** family. Let $b$ be the largest absolute correlation
on a pair whose difference has order above $N^{.444}$. The first
test forces such a pair with $b\ge N^{-.772}$. Applying the second
to a maximizing pair gives $b\ll N^{-.823}$, which is impossible for
large $N$. The gain of $.051$ in this comparison is local to that step.
The other bounds, including the dimension and word length estimates,
also constrain the final exponent.

[BeyondBounds](PowerGap/BeyondBounds.lean) joins the two constructions
in `Growth.MarkedContradiction.excludes` and proves the transfer
from the criterion to both certificates. This includes the order
test and the power-generator bound. The constants at this endpoint
are existential. The numerical formula in the earlier sections
still applies through $15/4$.

## Finite groups

The [finite-group supplement](../paper/finite-groups.pdf) (23 pp,
[TeX](../paper/finite-groups.tex)) starts from the relative short-series
certificate. Two modules apply the common exponent to the results below.
[FiniteEndpoint](PowerGap/FiniteEndpoint.lean) handles subnormal
subgroups. [NormalEndpoint](PowerGap/NormalEndpoint.lean) gives the
sharper estimates using only normal subgroups.

### Normal subgroups

Let $K_x$ be the normal closure of $x$. Theorem 15.1 concerns any
finitely generated group. Write $u=\sqrt{R/(mr)}$. If the growth
bound fails at $r\ge1$ and $2r < R\le\Delta$, there is a word
$x$ of length at most $ru$ with $[K_x,K_x]\subseteq B_A(rmu)$ and
order greater than $m$ in the abelianization of $K_x$.
For infinite groups take $\Delta=\infty$. In Lean,
`Growth.NormalScale.Reaches` says that every smaller ball omits an
element. `Found` excludes membership of $x^j$ in the commutator
subgroup for $1\le j\le m$, so the order can be infinite.

In a finite group $\varepsilon(G)$ is the maximum exponent of
the abelianization of a normal subgroup. `Growth.NormalResults.Bound G m`
means $\varepsilon(G)\le m$. Its local version `Local B m` only tests
normal subgroups whose commutators generate a subgroup contained in
$B$. Equivalently, it bounds the exponents of abelian normal sections
with kernel in $B$. Taking $B=B_A(R)$ rules out the preceding witness.

```lean
import PowerGap.NormalEndpoint
#print Growth.NormalScale.hull
#print Growth.NormalScale.Reaches
#print Growth.NormalScale.Found
#print Growth.NormalResults.Bound
#print Growth.NormalResults.Local
#check Growth.NormalResults.byOrder
#check Growth.NormalEndpoint.interval
#check Growth.NormalEndpoint.witness
#check Growth.NormalEndpoint.inverse
#check Growth.NormalEndpoint.growth
#check Growth.NormalResults.diameter
#check Growth.NormalEndpoint.relative_diameter
```

* [NormalSeeds](PowerGap/NormalSeeds.lean) controls normal closures
  by short conjugates. [NormalDepth](PowerGap/NormalDepth.lean)
  finds a nontrivial abelian term of a nilpotent derived series
  with short generators.
* [NormalSteps](PowerGap/NormalSteps.lean) treats the nilpotent and
  nonabelian simple cases of Section 18 and implements one step in a
  quotient. [NormalPoint](PowerGap/NormalPoint.lean) iterates this
  step, proving the covering alternative of Section 19.
* [NormalRadii](PowerGap/NormalRadii.lean) handles real radii,
  transfer to arbitrary universes, the choice of order threshold in
  Corollary 15.2 and the diameter bound with denominator $|B_A(r)|$.
  In `Growth.NormalEndpoint`, `interval` gives one constant throughout
  the common range, `witness` and `inverse` give the short elements,
  `growth` gives both local bounds and `relative_diameter` gives the
  estimate with $|A|$ in the denominator.

The polynomial estimates in Section 20 and the wreath product example
in Section 21 have paper proofs only.

### Subnormal subgroups and families

In `Growth.FiniteGroups`, `uniform` supplies one constant over the full
range, `interval` gives the scaled bounds, `anabelian` gives the unscaled
bounds and `relative_diameter` specializes the latter to the original
generators at the endpoint.

The parameter $m(G)$ is the maximum order of a cyclic quotient of
a subnormal subgroup of $G$. Given a positive integer $m\ge m(G)$,
`Growth.FiniteCriteria.Scaled` uses $\max\lbrace 1,\log(R/(mr))\rbrace$
in the two-radius estimate. The diameter estimate keeps $|B_A(r)|$ in
the denominator and has a prefactor $mr$. To inspect the statements use

```lean
import PowerGap.FiniteEndpoint
#check Growth.FiniteGroups.uniform
#check Growth.FiniteGroups.interval
#print Growth.FiniteCriteria.Scaled
#print Growth.SubnormalBound.Bound
#print Growth.SubnormalBound.Anabelian
#check Growth.SubnormalBound.anabelian_iff
#print Growth.SubnormalBound.Ordinary
#check Growth.FiniteCriteria.normal_families
#check Growth.FiniteCriteria.closed_families
```

* [FiniteSubnormal](PowerGap/FiniteSubnormal.lean) proves the chain
  estimate in Sections 2 and 3. `Bound G m` bounds element orders in
  subnormal abelianizations. `anabelian_iff` identifies `Bound G 1`
  with the absence of abelian composition factors.
* [FiniteFamilies](PowerGap/FiniteFamilies.lean) converts `Bound` to
  the cyclic quotient condition. It proves the extension bound and
  the criterion for families closed under normal subgroups and quotients.
* [FiniteQuotients](PowerGap/FiniteQuotients.lean) treats the
  relative diameter test for families closed under normal subgroups
  and the covering argument for an abelian kernel.
  [FiniteExamples](PowerGap/FiniteExamples.lean) gives examples
  distinguishing closure conditions.
* [FiniteProfiles](PowerGap/FiniteProfiles.lean) controls the dependence
  on the size of the marking and proves the absolute criterion.
  [FiniteBoundary](PowerGap/FiniteBoundary.lean) proves the single-radius
  tests and the sharp linear bounds of Sections 13 and 14.
* [FiniteCriteria](PowerGap/FiniteCriteria.lean) packages these results.
  Apply `normal_families` or `closed_families` to the witness of `uniform`
  and the relevant closure hypothesis. For fixed $m(G)\le M$ the
  coefficient loses at most a factor $(1+\log M)^\lambda$.
  The example with $A_5$ and the cyclic shift example of Section 9
  have paper proofs only.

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
See [the replay command for a low memory map limit](../VERIFICATION.md#replaying-on-a-machine-with-a-low-memory-map-limit) if needed.
Keep [lake-manifest.json](lake-manifest.json) unchanged. A first build needs
network access for the pinned Git sources and may require substantial
time and disk space.

[Verification](../VERIFICATION.md) records the checks for this snapshot.

## Dependencies

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The files in this subproject use the [Apache 2.0 license](LICENSE).
