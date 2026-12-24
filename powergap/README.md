# PowerGap

The [Lean certificate](PowerGap/Main.lean) and the
[natural-language proof](../paper/growth-gap.pdf) give the same endpoint

$$
\alpha_{\ast}=1+\frac{3000000}{1512400}=2+\frac{3719}{3781}.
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
| Rotations | [OrbitExclusion](PowerGap/OrbitExclusion.lean), [ExactPacking](PowerGap/ExactPacking.lean) | A cover of long products saves a fixed power of the dimension in the logarithm of the packing number. |
| Induction | [StepSize](PowerGap/StepSize.lean), [Fractional](PowerGap/Fractional.lean), [TightRound](PowerGap/TightRound.lean) | Round each dimension separately to retain the full power saving. |
| Real radii | [Slots](PowerGap/Slots.lean), [FractionalExchange](PowerGap/FractionalExchange.lean), [DimensionTransfer](PowerGap/DimensionTransfer.lean) | The discrete conclusions imply a certificate for every eligible real exponent. |
| Deductions | [Common](PowerGap/Common.lean), [Ascent](PowerGap/Ascent.lean), [Metric](PowerGap/Metric.lean), [Both](PowerGap/Both.lean) | Ascent gives virtual nilpotence. Collapse of the series in a simple group gives growth through the diameter. |

## Where the exponent enters

Put $q=10000$, $D=3000000$, $E=1512400$, and $H=1512400$.
Put $Q=6000001+2^{2^{4070}}$ and $T_*=Q$. The definitions
are in [DivisorScale](PowerGap/DivisorScale.lean) and
[ExactPacking](PowerGap/ExactPacking.lean). At each integer $t\ge T_*$
the rotation theorem has dimension bound $t^D$, word horizon $2^{t^H}$
and packing bound $2^{t^{D+E}}$.

[LocalPrior](PowerGap/LocalPrior.lean) states the estimate for
arbitrary centers. Let $T\ge Q$, $u\ge T$ and $P=2^{T^{1512398}}$.
In dimension at most $T^{3000000}$ the initial and final counts
in bits are $u^{4512400}$ and $u^{4512404}$. The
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

The finite estimates are in Section 24 of the [paper](../paper/growth-gap.pdf).
[LocalPrior](PowerGap/LocalPrior.lean) and
[FixedScales](PowerGap/FixedScales.lean) separate the word length from
the scale used to count centers. For the outer estimate this leaves
two tasks. First find a block of large enough dimension. Then count
how many rotations can act on that block.

1. [SmallInitial](PowerGap/SmallInitial.lean) uses C1 below when the
   initial dimension is at most $u^{2690000}$. Otherwise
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
   at termination. [AscentCost](PowerGap/AscentCost.lean) gives an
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
| A1 | [Fine](PowerGap/FineOrbitExclusion.lean) | 340000 | 5749940 | 5750004 |
| A2 | [Thin](PowerGap/ThinOrbitExclusion.lean) | 292000 | 5789940 | 5790004 |
| B1 | [Compact](PowerGap/CompactOrbitExclusion.lean) | 606500 | 5455940 | 5456004 |
| B2 | [Brief](PowerGap/BriefOrbitExclusion.lean) | 576000 | 5488940 | 5489004 |
| B3 | [Brisk](PowerGap/BriskOrbitExclusion.lean) | 546500 | 5514940 | 5515004 |
| B4 | [Quick](PowerGap/QuickOrbitExclusion.lean) | 510500 | 5544940 | 5545004 |
| B5 | [Swift](PowerGap/SwiftOrbitExclusion.lean) | 495500 | 5574940 | 5575004 |
| C1 | [Pace](PowerGap/PaceOrbitExclusion.lean) | 1016500 | 5029964 | 5030004 |
| C2 | [Shorter](PowerGap/ShorterOrbitExclusion.lean) | 998500 | 5046961 | 5047004 |
| C3 | [Closing](PowerGap/ClosingOrbitExclusion.lean) | 981000 | 5063958 | 5064004 |
| C4 | [Narrow](PowerGap/NarrowOrbitExclusion.lean) | 965500 | 5079955 | 5080004 |
| C5 | [TightEnd](PowerGap/TightEndOrbitExclusion.lean) | 949000 | 5094952 | 5095004 |
| C6 | [Faster](PowerGap/FasterOrbitExclusion.lean) | 935500 | 5109949 | 5110004 |
| C7 | [Succinct](PowerGap/SuccinctOrbitExclusion.lean) | 922000 | 5122946 | 5123004 |
| C8 | [Shifted](PowerGap/ShiftedOrbitExclusion.lean) | 877000 | 5170943 | 5171004 |
| C9 | [Latest](PowerGap/LatestOrbitExclusion.lean) | 874000 | 5229940 | 5230004 |

The first two rows use smaller estimates in dimension at most
$T^{300001}$. Rows B1–B5 use A1 and A2. Rows C1–C9 use the B rows.
Within the C rows, C9 is proved first. Each earlier row uses the next
one for small dimensions. This order avoids any appeal to the
outer theorem. [FineShadow](PowerGap/FineShadow.lean) and
[NestedScale](PowerGap/NestedScale.lean) give examples of how a
shorter estimate is rescaled.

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

[Verification](../VERIFICATION.md) records the checks for this snapshot.

## Dependencies

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The files in this subproject use the [Apache 2.0 license](LICENSE).
