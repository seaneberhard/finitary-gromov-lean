# Log-squared growth and short subnormal series

This is a separate Lean project in the same repository as Vtlean.
Theorems below are in `BGT.Gap.Power`. All logarithms are natural.

## One structural result at $\alpha=2$

Let $A$ be a finite generating set, $S=\{1\}\cup A\cup A^{-1}$ and
$B_A(R)=S^{\lfloor R\rfloor}$. The group can live in any universe.

[LogSquare.lean](PowerGap/LogSquare.lean) proves `short_series_squared`.
For every real $R\ge1$ the absolute cap

$$
\log |B_A(R)|\le 10^{-223}(\log R)^2
$$

gives a finite subnormal series from the trivial subgroup to the
whole group. For each successive pair $H\triangleleft K$, the image
of $K\cap B_A(R^{1/10})$ in $K/H$ covers the quotient or contains a
cyclic generator. The covering option implies finiteness. In the cyclic
option both finite and infinite cyclic groups are allowed.
[Witness.lean](PowerGap/Witness.lean) gives this definition as
`SeriesAt` and proves equivalence with Gupta's short chain on a ball.

The proof applies `Squared.Small.series` in
[Gupta’s library](https://github.com/agupta/math/blob/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean/GrowthGap/SquareRun.lean)
at a smaller input radius and pays for rounding. [Common.lean](PowerGap/Common.lean)
transfers the structure to any universe. [Both.lean](PowerGap/Both.lean)
deduces the following results from the same `common_square` criterion.

| Theorem | Assumptions | Conclusion |
| --- | --- | --- |
| `group_square` | $G$ is not virtually nilpotent, $R\ge1$ | $\log \lvert B_A(R)\rvert>10^{-223}(\log R)^2$ |
| `simple_square` | $G$ is nonabelian simple, $1\le R\le\operatorname{diam}(G,A)$ | $\log \lvert B_A(R)\rvert>10^{-223}(\log R)^2$ |
| `simple_diameter` | $G$ is nonabelian finite simple | $\log\operatorname{diam}(G,A)\le10^{112}\sqrt{\log \lvert G\rvert}$ |

For the first conclusion we ascend the series. For the second,
the last strict step must cover the group, so the diameter would
be at most $R^{1/10}$ if the cap held. The proof handles $R=1$
directly. [Metric.lean](PowerGap/Metric.lean) relates the word ball
to Mathlib's undirected Cayley graph for the given $A$. The diameter
endpoint is included. The last conclusion follows at that endpoint.
The certificate does not establish a common logarithmic exponent above two.

## Relative growth and the cost of ascent

For a group that is not virtually nilpotent, [Baseline.lean](PowerGap/Baseline.lean)
also gives `growth_squared_log_ratio`,

$$
\log (|B_A(R)|/|S|)>10^{-223}(\log R)^2 \qquad(R\ge16).
$$

This version comes from Anish Gupta’s
[relative log-squared criterion](https://github.com/agupta/math/blob/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean/GrowthGap/LogSquaredRelative.lean)
at integer radii. [Universe.lean](PowerGap/Universe.lean) constructs a
countable model and transfers the criterion back to the original group.
The hypothesis of the short-series theorem above concerns absolute volume.

For the following results $S$ is any finite symmetric set containing 1
in an ambient group. A short series at $L$ means `ShortChain (S^L) H`.
It starts with a subgroup contained in $S^L$. Each subsequent subgroup
contains its predecessor as a normal subgroup. Either $S^L$ meets every
coset of the preceding subgroup in the next one, or it contains a lift
of a cyclic generator. In the cyclic case Lean also records a generating
set of the preceding subgroup in $S^L$.

* [Ascent.lean](PowerGap/Ascent.lean) proves `ascent_binary`. If the
  series is short at $L\ge 2$ and $m\ge1$ is an integer with
  $|S^{50m^3 L}|<2^m|S|$, then $H$ is virtually nilpotent and has
  power rank at most $m-1$. There is one set of at most $m-1$ elements
  whose common $p$th powers generate a finite-index subgroup for every
  positive integer $p$. The more general `ascent` separates the base
  of the digit code from the witness length. For base $q$, each
  independent step costs at most $3(q-1)L$ in radius.
* [Grid.lean](PowerGap/Grid.lean) proves `growth_short_series`.
  If $H$ has a series short at $L\ge2$ and is not virtually nilpotent,
  the choices $q=2^t$ and $m=t2^t$ yield, for $X=R/L\ge400$,

  $$
  X(\log X)^2 \le 1{,}254{,}400\left(\log\frac{|S^R|}{|S|}\right)^3.
  $$

  Here $R,L$ are integers. The statement also allows a smaller $X$
  satisfying $400\le X\le R/L$. The hypothesis on the series is essential
  to this proof. The estimate applies to the ambient balls even when
  the series ends at a proper subgroup.
* [Volume.lean](PowerGap/Volume.lean) and
  [Reserve.lean](PowerGap/Reserve.lean) prove `image_reserve`.
  A homomorphic image inherits the relative growth cap after one step
  of radius loss. A nonidentity kernel element of length $w$ gives an
  additional absolute volume drop by a factor of two when the radius
  is reduced by $w$. The theorem includes the size condition on the
  image marking needed to pay for repeated radius losses.

## One-ball bound outside the perfect case

[Outside.lean](PowerGap/Outside.lean) proves `growth_outside` and
`growth_residually_soluble` for arbitrary universes. If the group
is not virtually nilpotent and every finitely generated perfect normal
subgroup is finite, then for every finite generating set $A$,

$$
|B_A(R)|>\exp(R^{1/12}/4)\qquad(R\ge1).
$$

In particular this applies if each nonidentity element survives in a
soluble quotient. The quotients may be infinite and their derived
lengths may be unbounded. Residual finiteness alone is a different
hypothesis. This theorem does not prove the general Gap Conjecture.

For an arbitrary group that is not virtually nilpotent,
[Alternative.lean](PowerGap/Alternative.lean) proves
`growth_or_perfect`. If $R\ge1$ and $R\ge(4\log|B_A(R)|)^{12}$, set

$$
m=\lfloor\log_2 |B_A(R)|\rfloor+1,\qquad d=g(m)+\lfloor\log_2 m\rfloor+5.
$$

Here $g$ is the dimension budget defined [below](#finite-soluble-actions).
The $d$th derived subgroup is infinite, finitely generated and perfect.
The quotient by this subgroup is virtually nilpotent. In particular
`growth_without_term` needs only the exclusion of this type of
derived term. [Radii.lean](PowerGap/Radii.lean) handles the small radii
using the strict inequality $|B_A(R)|>R$ for the groups in this theorem.

### Exact integer budgets

Write $D_i=G^{(i)}$ and suppose $S$ generates $G$, $1\in S=S^{-1}$,
$m\ge2$ and $|S^D|<2^m$. Set $d=g(m)+\lfloor\log_2 m\rfloor+5$ and $P=D_d$.

* If $D\ge4096m^{12}$, `perfect_reduction` in
  [Perfect.lean](PowerGap/Perfect.lean) shows $P$ is perfect.
  Every $D_i$ with $i\le d$ has generators of length at most
  $2048m^{11}$.
* If $D\ge6400m^{12}$, `perfect_quotient` in
  [Quotient.lean](PowerGap/Quotient.lean) also gives virtual
  nilpotence of $G/P$ and, when $P$ is finite, of $G$.
  More generally `Thin.image_vn` gives virtual nilpotence of every
  quotient in which the image of $P$ is finite.

### How the filtration works

Take $H=D_b$ at $b=g(m)+3$ and $A_i=D_{b+i}$.
The mod-prime action lemma gives $[H,A_i]\le A_i^p[A_i,A_i]$ on the
layers in use, where $C^p$ denotes the subgroup generated by $p$th
powers. Define $T_p(C)=C^p[H,C]$ and $F_i(C)=[A_i,C]$. For normal
subgroups $C\le H$, [Commute.lean](PowerGap/Commute.lean) shows
$F_i(T_p(C))\le T_p(F_i(C))$.

[Binary.lean](PowerGap/Binary.lean) doubles the chain from $H$ to
$[A_i,H]$ by appending its image under $F_i$ and shrinking the endpoint
to $[A_{i+1},H]$. The steps have target contained in $T_p$ of the source
for every prime. [PathCount.lean](PowerGap/PathCount.lean) counts
products in disjoint cosets at total radius bounded by the number of
steps times the generator length. Each doubling multiplies the length
budget by four. [Stop.lean](PowerGap/Stop.lean) checks both costs.

If a step is stationary, its source maps trivially to each tested
abelian layer by [Layers.lean](PowerGap/Layers.lean). The separation
lemma in [Separation.lean](PowerGap/Separation.lean) also shows why a
finite number of commutators suffices to reach the next layer. This
allows the virtual-nilpotence argument to start at the earlier term
$H$, keeping the exponent at $12$.

## Passing through subgroups and quotients

[Sections.lean](PowerGap/Sections.lean) proves `section_powers`.
Let $H\le G$, let $q:H\to F$ be a homomorphism, and let $A\subset F$ be
finite with

$$
q(H\cap S^2)\subseteq A\subseteq q(H\cap S^w).
$$

For $wr+1\le D$ one then has $|A^r||S|\le |S^D||A|$. The extra
letter pays for overlaps among the translates of $S$ by the chosen
lifts. The theorem applies even when $H$ has infinite index.

[Subquotient.lean](PowerGap/Subquotient.lean) combines this with the
optimized growth bound. Suppose $w,L\ge2$, $C\subseteq q(H\cap S^w)$,
and a series short with respect to $C^L$ ends at a subgroup $K\le F$
that is not virtually nilpotent. Neither generation nor symmetry is
required of the finite set $C$. For $400\le X\le r/L$ and $wr+1\le D$,
`growth_subquotient` gives

$$
X(\log X)^2\le 1{,}254{,}400\left(\log\frac{|S^D|}{|S|}\right)^3 .
$$

The proof uses $A=q(H\cap S^w)$ so the full denominator is available.
For the descent, `restart_section` keeps a set of small displacements
even when it extends outside the subgroup of interest.

[Splice.lean](PowerGap/Splice.lean) pulls a short series back through
a homomorphism whose kernel has both a short series and short generators.
The resulting radius is the maximum of the costs for the kernel and
the image. [Escape.lean](PowerGap/Escape.lean) proves the initial
spacing estimate up to any proper ball, including in finite groups.

## Derived subgroups

[Normal.lean](PowerGap/Normal.lean) proves `normal_generators`.
Suppose $H$ is normalized by $\langle S\rangle$ and generated by the
$\langle S\rangle$-conjugates of $H\cap S^b$ with $b\ge2$. If
$|S^D|<2^m|S|$ and $(2m+b)m+3\le D$, then $H\cap S^{2m+b}$ generates
$H$ as an ordinary subgroup. The proof starts the counting argument
inside $H\cap S^2$, which pays for overlaps with $S$.

[Derived.lean](PowerGap/Derived.lean) applies this at successive
commutator steps. If $m\ge1$ and $2m^2 4^k+3\le D$, the same cap
gives generators of the $k$th derived subgroup of $\langle S\rangle$
at length at most $2m4^k-m$. If this derived subgroup is
finite-by-nilpotent, `finite_down_test` uses a larger budget to prove
virtual nilpotence and a bound on power rank.

[Quartic.lean](PowerGap/Quartic.lean) gives the resulting growth
estimate. Assume $\langle S\rangle$ is not virtually nilpotent but
its $k$th derived subgroup is finite-by-nilpotent. For every real
$1600\le X\le D/4^k$, `growth_derived` proves

$$
X(\log X)^2 \le 36{,}966{,}400\left(\log\frac{|S^D|}{|S|}\right)^4 .
$$

The specialization `soluble_growth` uses Mathlib's derived series and
assumes $S$ generates the group and the $k$th derived subgroup is finite.
The bound depends on the depth $k$. It does not require a diameter
or cardinality bound on the finite subgroup.

## Finite soluble actions

[Linear.lean](PowerGap/Linear.lean) proves `Length.action_fee`.
A linear representation of a soluble group over any field with
finite image and dimension $n$ kills the derived subgroup at depth
$g(n)+3$. The function $g$ is defined by

| $n$ | 0 or 1 | 2 | 3 | 4 through 7 | at least 8 |
| --- | --- | --- | --- | --- | --- |
| $g(n)$ | 0 | 3 | 5 | 8 | $\lfloor\log_2(n^4)\rfloor$ |

It satisfies $g(ab)\ge g(a)+g(b)$ for $a,b\ge 1$. In particular
$4^{g(n)+3}\le64n^8$ for $n\ge1$. The original dimension induction
in Gupta's Lean library uses $64\lfloor\log_2 n\rfloor+4$.
Sharper estimates exist in the literature.

* [Perm.lean](PowerGap/Perm.lean) tracks separate budgets for all
  representations and for irreducible representations over an
  algebraically closed field. The latter save two steps. When a
  subgroup preserves a nonzero weight space, choose a simple
  submodule in it. A normal derived term fixing this submodule pointwise fixes
  every vector of the irreducible representation. This avoids repeatedly paying
  for a reducible module in the dimension induction. A separate induction
  on the index sums the costs of the primitive permutation actions.
* [Fee.lean](PowerGap/Fee.lean) uses the constraints $h\mid p^r$ and
  $p^r\le h^2$ on the index of a maximal abelian subgroup in a
  projective step. For $h\ge8$ the action in dimension $r$ fits
  directly, since $g(r)+4\le g(h)$. The smaller indices require
  an additional estimate on automorphisms.
* [Factors.lean](PowerGap/Factors.lean) proves that two consecutive
  factors of the derived series after the first cannot both have
  prime order. If $D_i\ne1$ in a finite soluble group, the group order has
  at least $i+1+\lfloor i/2\rfloor$ prime factors with multiplicity.
  [MatrixOrder.lean](PowerGap/MatrixOrder.lean) applies this count to
  the order of the general linear group. For instance
  $\mathrm{GL}_4(2)$ has order $20160$ with ten prime factors, hence
  the derived length of any soluble subgroup is at most seven.

[PrimeActions.lean](PowerGap/PrimeActions.lean) applies the estimate to
actions on finitely generated abelian groups modulo any prime.
[TwoLayers.lean](PowerGap/TwoLayers.lean) proves a separate
stabilization test. Write $D_i$ for the derived series. If
$[D_c,D_{c+j}]\le D_{c+j+1}$ for $j=1,2$, then $D_{c+2}$ is perfect.
The three subgroups lemma gives
$D_{c+2}\le [D_c,[D_c,D_{c+1}]]\le D_{c+3}$.

## Conditional implication

[Transfer.lean](PowerGap/Transfer.lean) proves `growth_from_series`
for $\alpha>0$ and $0<a<1$. Its hypothesis is a uniform short-series
criterion at length $R^a$ under the relative cap
$\exp((\log R)^\alpha)$ for all sufficiently large $R$. The resulting
growth estimate is uniform over groups and generating sets.
This implication alone supplies no such series criterion. A general
estimate at powers above two remains outside the certificate.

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

## Verification history

* [86a0818](../VERIFICATION.md) is the verified release candidate for
  exponent $1/12$. Both projects passed their builds and audits. PowerGap
  passed all 370 theorem checks in 32 modules and a fresh kernel replay
  including imports.
* [c932beb](https://github.com/seaneberhard/finitary-gromov-lean/commit/c932beb593c40d10cd1241ab4a6dc7ab0a1b74ec)
  is a verified release candidate for exponent $1/22$. Both
  projects passed their builds and audits. PowerGap passed all 278 theorem
  checks in 29 modules and a fresh kernel replay including imports.
* [2ab33e3](https://github.com/seaneberhard/finitary-gromov-lean/commit/2ab33e30ab55df1386bb1ad024f735e8fe44a382)
  is a verified release candidate. The build, audit of 86 theorems in
  11 modules and fresh kernel replay including imports all passed.
* [b57924a](https://github.com/seaneberhard/finitary-gromov-lean/commit/b57924ac4c8a8ec744efd8ac8ee87227784c07bf)
  passed the regular build and audit of 61 theorems in 7 modules.

Later commit messages record the checks run on their own sources.
The root Vtlean project has a separate toolchain and manifest.

## Provenance

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The proof of `Code.step` adapts the padded digit argument in
`GrowthGap.WideDigits`. The proof of `ascent` uses the induction in
`GrowthGap.ShortChain` with the cyclic extension theorem in
`GrowthGap.PolynomialLift`. The spacing and section arguments build on
`GrowthGap.GrowthBalls` and `GrowthGap.RelativeVolume`. The series
construction uses `GrowthGap.RelativePullback`. The normal-generation proof builds on
`GrowthGap.RelativeNormal` and `GrowthGap.ShortNormal`. The derived-series
argument uses `GrowthGap.PolynomialSeries`. The audit adapts
`GrowthGap.Checks`.
The files on finite soluble actions adapt Gupta's dimension induction
in `GrowthGap.SolvableCost`, `SolvableLayers`, `SolvableFlag`,
`SolvableElementary`, `SolvableIndex`, `SolvablePerm`, `SolvableWeight`,
`SolvableAbelian`, `SolvableIrred`, `SolvableLinear` and `LayerLinear`.
The filtration uses Gupta's `GrowthGap.LayerWords`,
`GrowthGap.LayerConjugation` and `GrowthGap.GapLeibniz`. The deduction
for the quotient uses the image argument of `GrowthGap.LayerConclusion`
with an earlier starting term for the ascent.
The short-series approach is also central to the work of Sean Eberhard
and Freddie Manners formalized in [Vtlean](../README.md).
The files in this subproject use the [Apache 2.0 license](LICENSE).
