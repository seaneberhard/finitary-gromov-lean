# Growth of finitely generated groups

**Largest certified exponent for absolute and relative growth**

$$
\alpha_{\ast}=2+\frac{2489}{2511}\approx2.99123855
$$

[Lean certificate](powergap/PowerGap/Main.lean) · [Natural-language proof (PDF)](paper/growth-gap.pdf) (91 pp) · [TeX source](paper/growth-gap.tex) · [Verification](VERIFICATION.md)

The absolute and relative bounds each use one positive constant for **every** $0<\alpha\le\alpha_{\ast}$.
Lean proves $\alpha_{\ast}=1+3000000/1506600$ in
[ExactPacking.lean](powergap/PowerGap/ExactPacking.lean). The fraction is exact.
The [proof guide](powergap/README.md#where-the-exponent-enters) gives
the explicit absolute coefficient $c$ and explains the exponent.

## Growth and diameter

Let $A$ be any finite generating set of $G$. Write $B_A(R)$ for the set of
elements represented by words of length at most $\lfloor R\rfloor$ in
$A\cup A^{-1}$. All logarithms are natural.

**Relative growth.** For real $r\ge1$ and an absolute constant $c_{\rm rel}>0$,
the [relative certificate](powergap/PowerGap/RatioCertified.lean) gives
the following [two-radius bound](powergap/PowerGap/RatioBetween.lean) uniformly in the size of $A$.

$$
\log\frac{|B_A(R)|}{|B_A(r)|}>c_{\rm rel}\left(\log\frac{R}{r}\right)^\alpha .
$$

| Groups | Real radii |
| --- | --- |
| Finitely generated groups that are not virtually nilpotent | $2r\le R$ |
| Nonabelian finite simple groups | $2r<R\le\mathrm{diam}(G,A)$ |

**Absolute growth.** Taking $r=1$ gives a lower bound for growth
relative to the size of $B_A(1)=\lbrace 1\rbrace\cup A\cup A^{-1}$. Dropping the
denominator gives the usual lower bound on the same range. The
[absolute certificate](powergap/PowerGap/Main.lean) also covers the
small radii and gives an explicit constant $c>0$ such that

$$
\log |B_A(R)|>c(\log R)^\alpha .
$$

This holds for every $R\ge1$ in the first case and for
$1\le R\le\mathrm{diam}(G,A)$ in the second.

**Relative diameter of finite simple groups.** Let $G$ be nonabelian finite simple,
$\Delta=\mathrm{diam}(G,A)$ and $S=B_A(1)=\lbrace 1\rbrace\cup A\cup A^{-1}$.
Taking $r=1$ and $R=\Delta$ gives the
[relative diameter bound](powergap/PowerGap/RatioBetween.lean#L47-L66)
for $\Delta>2$ and every $0<\alpha\le\alpha_{\ast}$. Since $A\subseteq S$,
[the same conclusion holds with the original generators](powergap/PowerGap/RatioDiameterConsequences.lean).

$$
\log\Delta
< \left(c_{\rm rel}^{-1}\log\frac{|G|}{|S|}\right)^{1/\alpha}
\le \left(c_{\rm rel}^{-1}\log\frac{|G|}{|A|}\right)^{1/\alpha}.
$$

For all diameters, with $X=|G|/|S|$ or $X=|G|/|A|$, this gives

$$
\Delta\le\max\left\lbrace 2,\exp\left((c_{\rm rel}^{-1}\log X)^{1/\alpha_{\ast}}\right)\right\rbrace.
$$

This sharpens [Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3),
which gives $\Delta\le\max\lbrace C_{\varepsilon},X^{\varepsilon}\rbrace$ for
every $\varepsilon>0$ with $X=|G|/|S|$. Since $\alpha_{\ast}>1$, the new bound
grows more slowly than every positive power of $X$. The cutoff at two is
necessary. Removing one involution from the full marking of an alternating
group gives diameter two with $X$ tending to one as the degree grows.

## The common short series

In **any** finitely generated group, a single radius $R\ge1$ satisfying
$\log |B_A(R)|\le c(\log R)^\alpha$ gives a finite subnormal series
from $1$ to $G$. Each successive pair $H\triangleleft K$ satisfies at
least one of the following conditions.

- $K/H$ is finite and every coset meets $B_A(R^{1/10})$.
- $K/H$ is cyclic and some generator has a lift in $K\cap B_A(R^{1/10})$.

The [relative criterion](powergap/PowerGap/RatioComplete.lean) uses

$$
M_R=\log\frac{|B_A(R)|}{|B_A(1)|}\le c_{\rm rel}(\log R)^\alpha ,\qquad R\ge2 .
$$

It gives the same series with witness radius $\max(2,R^{1/10})$
and proves virtual nilpotence. A single set of at most $2M_R/\log R$
elements generates a finite-index subgroup after raising its elements
to any fixed positive integer power. For $R\ge1024$, if all elements of
$B_A(R^{1/10})$ have order at most $R^{1/16}$, that ball covers the group.

## Proof method

The [proof](paper/growth-gap.pdf) compresses translations on one ball.
A least counterexample would yield many separated rotations whose
long products admit a small cover. The
[rotation estimate](powergap/PowerGap/ExactPacking.lean) rules this out.
The rotation estimate uses sixteen [shorter packing estimates](powergap/README.md#the-rotation-bound).
Each supplies a bound for smaller subspaces at a word length that
is independent of the precision parameter. This lets us
[combine restrictions to several subspaces](powergap/PowerGap/KernelUnion.lean)
without spending the full length again on each one.

[ConvexSelection](powergap/PowerGap/ConvexSelection.lean) chooses a block
with many separated words per dimension. The loss in the sum of squared
dimensions at a split pays for a more accurate record.
[VariableRecords](powergap/PowerGap/VariableRecords.lean) chooses how many columns to record.
A smaller initial dimension gives a higher density of words and needs
fewer stages. [ReserveExpansion](powergap/PowerGap/ReserveExpansion.lean)
divides the initial dimensions into four ranges. The two largest ranges
allow up to five selections in all, ending with
[LastPassSelect](powergap/PowerGap/LastPassSelect.lean) or
[NearLastSelect](powergap/PowerGap/NearLastSelect.lean).
This raises the lower bound on the dimension available for the digit count.

[TurnBands](powergap/PowerGap/TurnBands.lean) adjusts the number of
orientations used in the tensor estimate to the selected dimension.
In each preliminary interval we either find a word with a better
trace or [bound the number of rotations](powergap/PowerGap/TraceBudget.lean).
[AscentCost](powergap/PowerGap/AscentCost.lean) accounts for rounding the
number of averaging steps to an integer. At termination
[TermFees](powergap/PowerGap/TermFees.lean) checks separate length and
counting estimates for the groups of spectral components and the remainder.
In high dimension [BulkStrong](powergap/PowerGap/BulkStrong.lean)
uses the actual ratio of rank to dimension in the trace estimate.
This reduces the number of exceptional directions.
In two of the shorter estimates the proof also
[chooses an interval according to the size of the mesh](powergap/PowerGap/DensityJump.lean).
A large mesh allows a larger charge at the next step.

The simple group deduction uses no classification. The last proper
subgroup of the series is normal in $G$, hence trivial. Since $G$ is
noncyclic, the short ball must cover all of $G$.

The proof builds on Sean Eberhard and Freddie Manners’ short-series
method and [Anish Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean).
[Proof guide](powergap/README.md) · [Source credits](powergap/NOTES.md#provenance)

## Building and checking

With Git and elan installed, run the following from the repository root.

```sh
cd powergap
bash scripts/check.sh
```

Add `--fresh` for a full kernel replay including dependencies.
The [formal statement](powergap/PowerGap/Certificate.lean) and the
[proof of the endpoint](powergap/PowerGap/Main.lean) can be inspected with

```lean
import PowerGap.Main

open BGT.Gap.Power

#print Certificate
#print endpoint
#print commonCoefficient
#check endpoint_eq
#check endpoint_improves
#check certified_upto
#check certified_endpoint
#check endpoint_diameter
#check certified_relative_upto
#check certified_relative_endpoint
#check Ratio.RelativeCertificate.growth_between
#check Ratio.RelativeCertificate.simple_between
#check Ratio.RelativeCertificate.diameter
#check endpoint_relative_diameter
#check Ratio.RelativeCertificate.diameter_generators
#check Ratio.RelativeCertificate.diameter_all
#check Ratio.RelativeCertificate.diameter_generators_all
#check Ratio.RelativeCertificate.diameter_subpower
#print axioms Ratio.RelativeCertificate.diameter
#print axioms endpoint_relative_diameter
#print axioms Ratio.RelativeCertificate.diameter_subpower
#print axioms certified_relative_upto
#print axioms certified_upto
#print axioms endpoint_diameter
```

The [separate Vtlean development](RESEARCH.md) uses its own toolchain.
Run `bash scripts/check-release.sh --fresh` at the root to check both
projects and replay PowerGap. The [verification record](VERIFICATION.md)
explains how to identify and reproduce this milestone.
