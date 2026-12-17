# Group growth and Cayley diameter in Lean 4

The original `Vtlean` project formalizes two results from the 9 December draft by Sean Eberhard
and Freddie Manners. They give a uniform lower bound on the growth of groups
that are not virtually nilpotent and a bound on the diameter of every Cayley
graph of a finite nonabelian simple group.

See the [verified revisions and reproduction steps](VERIFICATION.md).
Run `bash scripts/check-release.sh` to check both projects.

## The log-squared result for both classes

The [PowerGap project](powergap/) proves the two growth statements
at logarithmic exponent $\alpha=2$ with a common constant. If $G$ is
not virtually nilpotent, then for every real $R\ge1$,

$$
\log |B_S(R)|>10^{-223}(\log R)^2.
$$

For a nonabelian finite simple group the same estimate holds throughout
$1\le R\le\operatorname{diam}(G,S)$, including the endpoint. It gives

$$
\log\operatorname{diam}(G,S)\le 10^{112}\sqrt{\log |G|}.
$$

Both [proofs](powergap/PowerGap/Both.lean) use one
[short-series criterion](powergap/PowerGap/LogSquare.lean) at witness
length $R^{1/10}$, derived from
[Anish Gupta’s growth-gap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean).
The project also contains a relative estimate for arbitrary groups outside
virtual nilpotence. Logarithmic powers above two for both classes remain
outside the certificate.

## A separate bound with an extra hypothesis

The [one-ball alternative](powergap/PowerGap/Alternative.lean) isolates
an infinite finitely generated perfect derived subgroup with virtually
nilpotent quotient. If $G$ is not virtually nilpotent and every finitely
generated perfect normal subgroup is finite, the
[growth theorem](powergap/PowerGap/Outside.lean) gives

$$
|B_S(R)|>\exp(R^{1/12}/4)\qquad(R\ge1).
$$

This includes residually soluble groups. The general stretched-exponential
growth gap is still open.

The PowerGap Lean version differs from the root project's version. Run

```sh
(cd powergap && bash scripts/check.sh)
```

See the [proof status and build instructions](powergap/README.md).
The statements and build commands below refer to the original development.

## Main results

Let $S$ be a finite generating set of $G$. The [word ball](Vtlean/NonVN/Target.lean#L26)
$B_S(R)$ consists of products of at most $\lfloor R\rfloor$ letters from
$S\cup S^{-1}$. All logarithms are natural. Write $\ell(t)=\log(e+t)$.

**Growth outside virtual nilpotence.** If $G$ has no nilpotent subgroup of
finite index, then for every real $R\ge 1$,

$$
\log \lvert B_S(R)\rvert \ge b\,\frac{(\log R)^2}{\ell(\log R)^4}.
$$

The same $b>0$ works for all groups and generating sets. See
[`nonVN_growth`](Vtlean/NonVN/Growth.lean#L82) and the
[criterion for virtual nilpotence at a single radius](Vtlean/NonVN/Growth.lean#L62).

**Finite simple groups.** If $G$ is finite, nonabelian and simple, the same
growth estimate holds for every real $1\le R\le D$, where $D$ is the
[undirected Cayley diameter](Vtlean/FiniteSimple/Metric.lean) of $(G,S)$.
Evaluating the estimate at $D$ gives

$$
\log D \le C \sqrt{\log \lvert G\rvert}\,\ell(\log \lvert G\rvert)^2.
$$

[`growth_and_diameter`](Vtlean/FiniteSimple/Diameter.lean#L76) proves both
bounds together. One can take $b=\exp(-9{,}000{,}000)$ and
$C=\exp(4{,}500{,}000)$. The [same growth constant](Vtlean/NonVN/IntegerGrowth.lean#L66)
works in the first result.

## Reading the proofs

Both arguments start with a [short subnormal series](Vtlean/NonVN/ShortSeries.lean#L29)
obtained if the growth bound fails at one radius. In a finite simple group,
simplicity forces a smaller ball to cover the group. In the general case,
ascending the series gives a nilpotent subgroup of finite index.

- [Finite simple groups](FINITE_SIMPLE.md) explains the diameter argument, including the maximum over all generating sets.
- [The growth argument](ARGUMENT.md) explains the descent, packing estimates and cyclic extensions.
- [Guide to the Lean sources](RESEARCH.md) links the steps of the proof to individual files.

To inspect the statements in Lean, import [`Vtlean`](Vtlean.lean).

```lean
import Vtlean

#check Vtlean.NonVN.short_series_explicit
#check Vtlean.NonVN.nonVN_growth
#check Vtlean.FiniteSimple.growth_and_diameter
#check Vtlean.FiniteSimple.diameter_max_subpolynomial
#print axioms Vtlean.FiniteSimple.growth_and_diameter
```

## Building and checking

Install Git and [elan](https://github.com/leanprover/elan). From the root of a
clone or source archive, run

```sh
lake build
```

[`lean-toolchain`](lean-toolchain) selects Lean **4.34.0-rc1**.
[`lake-manifest.json`](lake-manifest.json) pins Mathlib, PFR and their
dependencies. Keep the manifest unchanged to reproduce the build. The first
build needs network access and can take a while.

For the theorem checks and examples, run

```sh
./scripts/check-finite-simple.sh
lake env lean examples/WordDiameter.lean
```

The [Bash script](scripts/check-finite-simple.sh) checks the statements and
axiom dependencies of both results, traces the two proofs and runs three
[examples on the alternating group $A_5$](scripts/CheckA5.lean).
It includes [the growth checks](scripts/check-nonvn.sh). The [word example](examples/WordDiameter.lean#L35)
bounds the length of a word connecting any two elements.

To replay the library in Lean’s kernel, run

```sh
lake env leanchecker --fresh -v Vtlean
```

## Citation

For the mathematics, cite the work of Sean Eberhard and Freddie Manners.
To identify the version of this formalization you used, cite the Git commit
or the DOI of the corresponding Zenodo release.
