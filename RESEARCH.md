# Guide to the Lean sources

The library has two entry points, [`Vtlean.NonVN`](Vtlean/NonVN.lean) and
[`Vtlean.FiniteSimple`](Vtlean/FiniteSimple.lean). Import `Vtlean` to use both.
For a mathematical account, see [the growth argument](ARGUMENT.md) and
[the finite simple group proof](FINITE_SIMPLE.md).

## Growth outside virtual nilpotence

All declarations in this section are in `Vtlean.NonVN`. For $R\ge 1$, set
$\ell(x)=\log(e+x)$. The coefficient $b=\exp(-9{,}000{,}000)$ works in

$$
\log\lvert B_S(R)\rvert \ge b\,\frac{(\log R)^2}{\ell(\log R)^4}.
$$

For $R\ge 3$ the same coefficient works with the ordinary iterated logarithm,

$$
\lvert B_S(R)\rvert \ge R^{\,b\log R/(\log\log R)^4}.
$$

[`IntegerGrowth.lean`](Vtlean/NonVN/IntegerGrowth.lean) proves this by
bounding $\ell(\log R)$ above by $32\log\log R$ and using the stronger
coefficient `growthConstant` in the proof.

| What to look up | Lean declarations |
| --- | --- |
| Finite products and ordinary words | [`ball`](Vtlean/NonVN/Target.lean#L26), [`mem_ball_iff`](Vtlean/NonVN/WordBall.lean), [`wordSet_eq`](Vtlean/NonVN/WordForms.lean) |
| One uniform coefficient for all groups and generating sets | [`nonVN_growth`](Vtlean/NonVN/Growth.lean#L82), [`growth_explicit`](Vtlean/NonVN/IntegerGrowth.lean#L66) |
| Exponential and power forms | [`nonVN_growth_exp`, `nonVN_growth_rpow`](Vtlean/NonVN/Growth.lean) |
| Ordinary iterated logarithm for real or integer radii | [`nonVN_growth_loglog`, `nonVN_growth_nat`](Vtlean/NonVN/IntegerGrowth.lean) |
| Arbitrary finite sets with words described by lists | [`nonVN_growth_words`](Vtlean/NonVN/WordForms.lean) |
| Lower bound with exponent $2-\eta$ for $0<\eta\le 1$ | [`nonVN_growth_two_sub`](Vtlean/NonVN/WordForms.lean) |
| Virtual nilpotence from a strict upper bound at one radius $R>1$ | [`virtually_nilpotent_of_small_ball`](Vtlean/NonVN/Growth.lean#L62) |

## From the shared series to the two conclusions

[`short_series_explicit`](Vtlean/NonVN/ShortSeries.lean#L29) gives a subnormal
series when the lower bound fails at a single radius. Each factor has
representatives for all its cosets in the short ball or a short lift of a
cyclic generator. [`Series.lean`](Vtlean/NonVN/Series.lean) defines these
conditions. The two proofs use this information differently.

- **Finite simple groups.** [`Collapse.lean`](Vtlean/FiniteSimple/Collapse.lean)
  uses simplicity to show that the short ball covers the group.
  [`Growth.lean`](Vtlean/FiniteSimple/Growth.lean) contradicts the definition of
  diameter. [`Diameter.lean`](Vtlean/FiniteSimple/Diameter.lean) applies the
  resulting estimate at the diameter itself.
- **Groups outside virtual nilpotence.** [`Products.lean`](Vtlean/NonVN/Products.lean)
  counts infinite factors by forming distinct short products. In
  [`Series.ascend_uniform`](Vtlean/NonVN/Growth.lean), each finite-index step
  preserves the nilpotent subgroup already found. Each infinite cyclic step
  uses [`Extension.cyclic_extension`](Vtlean/NonVN/CyclicStep.lean) at the
  same radius $\sqrt R$.

## How the short series is constructed

| Step | Key files in `Vtlean/NonVN` |
| --- | --- |
| Construct a vector of small drift in the regular representation | [Regular](Vtlean/NonVN/Regular.lean), [Cutoff](Vtlean/NonVN/Cutoff.lean), [Diffusion](Vtlean/NonVN/Diffusion.lean) |
| Transfer estimates from the Cayley walk and choose a time of small entropy increase | [Cayley](Vtlean/NonVN/Cayley.lean), [GoodTime](Vtlean/NonVN/GoodTime.lean), [MeanShift](Vtlean/NonVN/MeanShift.lean) |
| Select a spectral subspace and bound its energy and leakage | [GeometricCap](Vtlean/NonVN/GeometricCap.lean), [LevelSelection](Vtlean/NonVN/LevelSelection.lean), [TraceGap](Vtlean/NonVN/TraceGap.lean), [BandConstruction](Vtlean/NonVN/BandConstruction.lean) |
| Produce separated values by deterministic rounding and a walk estimate | [Quantization](Vtlean/NonVN/Quantization.lean), [Endpoint](Vtlean/NonVN/Endpoint.lean), [WalkPacking](Vtlean/NonVN/WalkPacking.lean), [Band](Vtlean/NonVN/Band.lean) |
| Find short generators and control their commutators | [Collision](Vtlean/NonVN/Collision.lean), [Milnor](Vtlean/NonVN/Milnor.lean), [DerivedGenerators](Vtlean/NonVN/DerivedGenerators.lean), [Evaluation](Vtlean/NonVN/Evaluation.lean) |
| Turn separation into a reduction in volume | [Packing](Vtlean/NonVN/Packing.lean), [Motion](Vtlean/NonVN/Motion.lean), [OneStep](Vtlean/NonVN/OneStep.lean) |
| Iterate the reduction and lift the resulting series | [Calibration](Vtlean/NonVN/Calibration.lean), [Descent](Vtlean/NonVN/Descent.lean), [Lift](Vtlean/NonVN/Lift.lean), [ShortSeries](Vtlean/NonVN/ShortSeries.lean) |

## Checking dependencies

[`TraceNonVN.lean`](scripts/TraceNonVN.lean) traverses the proof of
`nonVN_growth`. It checks that the proof uses `Extension.cyclic_extension`
and excludes the conditional route through `nonVN_growth_of_cyclic`.
[`TraceFiniteSimple.lean`](scripts/TraceFiniteSimple.lean) verifies that
`growth_and_diameter` uses the shared series and is independent of both
the cyclic extension argument and the virtual nilpotence conclusion.
The [build instructions](README.md#building-and-checking) run both traces.
