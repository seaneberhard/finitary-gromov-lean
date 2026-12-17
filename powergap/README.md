# A relative growth gap and short subnormal series

This is a separate Lean project in the same repository as Vtlean.
Its statements use natural logarithms. All theorems below are in
`BGT.Gap.Power`.

## Checked bounds

For a finite generating set $A$, put $S=\{1\}\cup A\cup A^{-1}$
and $B_A(R)=S^{\lfloor R\rfloor}$. The group can live in any universe.
For a group that is not virtually nilpotent, [Baseline.lean](PowerGap/Baseline.lean)
proves

$$
\begin{aligned}
\log |B_A(R)| &>10^{-223}(\log R)^2 && (R\ge 1),\\
\log (|B_A(R)|/|S|) &>10^{-223}(\log R)^2 && (R\ge 16).
\end{aligned}
$$

These are `growth_squared` and `growth_squared_log_ratio`. They follow
from Anish Gupta’s [relative log-squared criterion](https://github.com/agupta/math/blob/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean/GrowthGap/LogSquaredRelative.lean)
at integer radii. The smaller coefficient pays for rounding.
[Universe.lean](PowerGap/Universe.lean) constructs a countable model and
transfers the criterion back to the original group.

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

  $
  X(\log X)^2 \le 1{,}254{,}400\left(\log\frac{|S^R|}{|S|}\right)^3.
  $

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

## Passing through subgroups and quotients

[Sections.lean](PowerGap/Sections.lean) proves `section_powers`.
Let $H\le G$, let $q:H\to F$ be a homomorphism, and let $A\subset F$ be
finite with

$
q(H\cap S^2)\subseteq A\subseteq q(H\cap S^w).
$

For $wr+1\le D$ one then has $|A^r||S|\le |S^D||A|$. The extra
letter pays for overlaps among the translates of $S$ by the chosen
lifts. The theorem applies even when $H$ has infinite index.

[Subquotient.lean](PowerGap/Subquotient.lean) combines this with the
optimized growth bound. Suppose $w,L\ge2$, $C\subseteq q(H\cap S^w)$,
and a series short with respect to $C^L$ ends at a subgroup $K\le F$
that is not virtually nilpotent. Neither generation nor symmetry is
required of the finite set $C$. For $400\le X\le r/L$ and $wr+1\le D$,
`growth_subquotient` gives

$
X(\log X)^2\le 1{,}254{,}400\left(\log\frac{|S^D|}{|S|}\right)^3 .
$

The proof uses $A=q(H\cap S^w)$ so the full denominator is available.
For the descent, `restart_section` keeps a set of small displacements
even when it extends outside the subgroup of interest.

[Splice.lean](PowerGap/Splice.lean) pulls a short series back through
a homomorphism whose kernel has both a short series and short generators.
The resulting radius is the maximum of the costs for the kernel and
the image. [Escape.lean](PowerGap/Escape.lean) proves the initial
spacing estimate up to any proper ball, including in finite groups.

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
construction uses `GrowthGap.RelativePullback`. The audit adapts `GrowthGap.Checks`.
The short-series approach is also central to the work of Sean Eberhard
and Freddie Manners formalized in [Vtlean](../README.md).
The files in this subproject use the [Apache 2.0 license](LICENSE).
