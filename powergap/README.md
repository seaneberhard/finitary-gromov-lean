# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{58260000}{27188000}=\frac{22}{7}.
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
* [RatioDiameterConsequences](PowerGap/RatioDiameterConsequences.lean) gives
  the bound in terms of $\log(|G|/|A|)$, both versions with a cutoff of two
  for arbitrary diameters, and the comparison with every positive power of
  $|G|/|B_A(1)|$. The specialization to the endpoint with denominator $|A|$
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
| Rotations | [FrontExact](PowerGap/FrontExact.lean), [FrontCutoff](PowerGap/FrontCutoff.lean), [ExactPacking](PowerGap/ExactPacking.lean) | The dimension and length exponents have ratio $15/7$. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Fractional](PowerGap/Fractional.lean), [TightRound](PowerGap/TightRound.lean) | Round each dimension separately to retain the full power saving. |
| Real radii | [Slots](PowerGap/Slots.lean), [FractionalExchange](PowerGap/FractionalExchange.lean), [DimensionTransfer](PowerGap/DimensionTransfer.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

Put $q=10000$, $D=58260000$, $E=27188000$, and $H=27188000$.
Put $Q=6000001+2^{2^{4070}}$ and $T_*=Q$. The definitions
are in [DivisorScale](PowerGap/DivisorScale.lean), [PaceSmallInitial](PowerGap/PaceSmallInitial.lean)
and [ExactPacking](PowerGap/ExactPacking.lean). The maximum defining
$T_*$ reduces to $Q$ since $10^{160}<2^{4070}$. At each integer $t\ge T_*$
the rotation theorem has dimension bound $t^D$, word horizon $2^{t^H}$
and packing bound $2^{t^{D+E}}$.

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
The matrix estimate needed to reach exponent four remains open.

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

Sections 25–57 of the [paper](../paper/growth-gap.pdf) give the next
packing argument. It uses the preceding bounds before they are
converted to growth estimates. For the exact inputs and the final
implication see [FrontExact](PowerGap/FrontExact.lean).

1. [FrontProfile](PowerGap/FrontProfile.lean) checks how to rescale
   the product estimates. A small summand can have dimension as large
   as $t^{54000000}$. A quadratic record on that summand would cost
   $t^{108000000}$ entries, exceeding the initial budget of $t^{85448000}$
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
5. [FrontPackingEnd](PowerGap/FrontPackingEnd.lean) is conditional on
   the two product estimates. [FrontExact](PowerGap/FrontExact.lean)
   supplies both. [FrontCutoff](PowerGap/FrontCutoff.lean) gives the
   explicit scale used by [ExactPacking](PowerGap/ExactPacking.lean)
   and [RatioExact](PowerGap/RatioExact.lean).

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
time and disk space. The root-level `lake build` checks Vtlean separately.

[Verification](../VERIFICATION.md) records the checks for this snapshot.

## Dependencies

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The files in this subproject use the [Apache 2.0 license](LICENSE).
