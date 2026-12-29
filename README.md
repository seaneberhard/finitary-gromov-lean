# Growth of finitely generated groups

**Absolute and relative growth for every fixed logarithmic exponent below four**

$$
0<\alpha<4.
$$

[Lean theorems](powergap/PowerGap/UniformAssemble.lean) · [Natural-language proof (PDF)](paper/growth-gap.pdf) (239 pp) · [TeX source](paper/growth-gap.tex) · [Verification](VERIFICATION.md)

For each fixed $0<\beta<4$ there are constants $c,c_{\rm rel}>0$ that
work for **all** $0<\alpha\le\beta$ in the bounds below. They are
independent of the group, generators and radii. The same proof gives
growth with logarithmic exponent $4-o(1)$ uniformly in those data.
The case $\alpha=4$ with a fixed positive constant remains open.

For $\beta=\frac{15}{4}$, [ExactPacking](powergap/PowerGap/ExactPacking.lean)
gives an explicit formula for the absolute coefficient $c$.
The [proof guide](powergap/README.md#where-the-exponent-enters)
explains that formula and the [iteration](powergap/README.md#the-iteration-below-four)
which extends the range.

## Growth and diameter

Let $A$ be any finite generating set of $G$. Write $B_A(R)$ for the set of
elements represented by words of length at most $\lfloor R\rfloor$ in
$A\cup A^{-1}$. All logarithms are natural.

**Relative growth.** For real $r\ge1$ and a constant $c_{\rm rel}>0$,
[the relative certificate](powergap/PowerGap/UniformAssemble.lean) gives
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
[absolute certificate](powergap/PowerGap/UniformAssemble.lean) also covers the
small radii and gives a constant $c>0$ such that

$$
\log |B_A(R)|>c(\log R)^\alpha .
$$

This holds for every $R\ge1$ in the first case and for
$1\le R\le\mathrm{diam}(G,A)$ in the second.

**Relative diameter of finite simple groups.** Let $G$ be nonabelian finite simple,
$\Delta=\mathrm{diam}(G,A)$ and $S=B_A(1)=\lbrace 1\rbrace\cup A\cup A^{-1}$.
Taking $r=1$ and $R=\Delta$ gives the
[relative diameter bound](powergap/PowerGap/RatioBetween.lean#L47-L66)
for $\Delta>2$ and every $0<\alpha\le\beta$. Since $A\subseteq S$,
[the same conclusion holds with the original generators](powergap/PowerGap/RatioDiameterConsequences.lean).

$$
\log\Delta
< \left(c_{\rm rel}^{-1}\log\frac{|G|}{|S|}\right)^{1/\alpha}
\le \left(c_{\rm rel}^{-1}\log\frac{|G|}{|A|}\right)^{1/\alpha}.
$$

For all diameters, with $X=|G|/|S|$ or $X=|G|/|A|$, this gives

$$
\Delta\le\max\left\lbrace 2,\exp\left((c_{\rm rel}^{-1}\log X)^{1/\beta}\right)\right\rbrace.
$$

This sharpens [Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3),
which gives $\Delta\le\max\lbrace C_{\varepsilon},X^{\varepsilon}\rbrace$ for
every $\varepsilon>0$ with $X=|G|/|S|$. For any fixed $\beta>1$ the new bound
grows more slowly than every positive power of $X$. The cutoff at two is
necessary. Removing one involution from the full marking of an alternating
group gives diameter two with $X$ tending to one as the degree grows.

**Uniform asymptotics.** There is a single nonincreasing function
$\varepsilon(x)>0$ tending to zero for which we can use
$(\log x)^{4-\varepsilon(x)}$ as the strict lower bound for large $x$.
Here $x=R/r$ for relative growth and $x=R$ for absolute growth.
The [relative diameter consequence](powergap/PowerGap/UniformIndex.lean)
can also be written, with $y=\log(|G|/|A|)$, as

$$
\log\Delta < y^{1/4+o(1)}\qquad (y\to\infty).
$$

More generally, there are $Y\ge1$ and a nonincreasing $\rho(y)>0$
tending to zero such that for $r\ge1$ and
$y\ge\max\lbrace Y,\log(|G|/|B_A(r)|)\rbrace$,

$$
\Delta < r\exp\left(y^{1/4+\rho(y)}\right).
$$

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
[rotation estimates](powergap/PowerGap/UniformBasis.lean) rule this out.
The [preliminary packing bounds](powergap/README.md#the-rotation-bound)
also apply to covers whose centers need not be separated. This matters
when we compress to a subspace.

**How the proof crosses three.** Write $\alpha=1+1/\gamma$. In ambient
dimension $n$, suppose the exceptional space has dimension $n^a$ and the
logarithm of the available word length on a selected block is $n^s$.
Recording the entire exceptional matrix costs $n^{2a}$ entries. Together
with the cost of choosing the block and the initial trace estimate, this
would require

$$
\frac{1-\gamma}{2}\le s\le\frac{3\gamma-1}{2}.
$$

At $\gamma=1/2$ both ends are $1/4$. For $\gamma=4/11$
the lower bound is $7/22$ and the upper bound is $1/22$. The
gap of $3/11$ already occurs before rounding. The proof gets around
this problem by [applying product estimates on smaller spaces](powergap/PowerGap/FrontExact.lean).
We [choose among six ranges](powergap/PowerGap/FrontSixthHit.lean)
by restricting products on
[successive sets of coordinates](powergap/PowerGap/FrontQuietCount.lean).
A [spectral projection](powergap/PowerGap/FrontSixthMassTravel.lean)
removes large eigenvalues of a covariance operator before the next
rank estimate. The [retained mass](powergap/PowerGap/FrontSixthMassSquare.lean)
still controls normalization. For purity $p$ this reduces the loss
in the squared norm of the cuts from $p^{-3}$ to $p^{-2}$.

**Using the improvement a second time.** Projecting onto a subspace
can bring distinct cover centers very close together. To get an
estimate that works again on that subspace we [count short words in a
small ball](powergap/PowerGap/FoldLocal.lean) and control
[several coordinates at once](powergap/PowerGap/FoldDirect.lean).
This gives a [shorter product length for arbitrary centers](powergap/PowerGap/CapPrior.lean).
It lets us [choose among five larger ranges](powergap/PowerGap/RampSelect.lean)
and count conjugates using the words available on each block.
We [repeat the change of scale](powergap/PowerGap/RampPrior.lean)
to reach [five further ranges](powergap/PowerGap/RiseSelect.lean).

**How the bound passes 3.5.** The loss of $p^{-2}$ would be too
large in the sixteenth range. We compare
[several spectral cutoffs](powergap/PowerGap/FrontSixteenthMassDiscard.lean).
If every cutoff left too little squared mass, the trace discarded
between successive cutoffs would sum to less than the trace we
had to discard. This gives a [bound](powergap/PowerGap/FrontSixteenthMassFinal.lean) of order $p^{-3/2}$
for the loss. The [trace iteration](powergap/PowerGap/FrontSixteenthPowerEnd.lean)
then rules out that range.

**From sixteen ranges to twenty-one.** We use the resulting estimate
on smaller spaces [once more](powergap/PowerGap/RisePrior.lean).
Shortening the two [averaging intervals](powergap/PowerGap/FrontTwentyFirstWindowPair.lean)
lets us test more conjugates at the same precision.
A [new choice of the scalar test](powergap/PowerGap/FrontTwentyFirstDetectRebase.lean)
allows the [iteration](powergap/PowerGap/FrontTwentyFirstPowerEnd.lean)
to continue with fewer powers after the first step.
This gives a [product bound](powergap/PowerGap/StridePacking.lean)
that we can apply on smaller spaces again.

**From twenty-one ranges to twenty-six.** In these five ranges
we need two words whose quotient avoids approximate scalar powers.
The previous polynomial test has too high a degree. We use
[two averaging scales](powergap/PowerGap/FrontTwentySixthWindowPair.lean)
to find [one projection](powergap/PowerGap/FrontTwentySixthLateScreen.lean)
with high accuracy on short words and
[small traces](powergap/PowerGap/FrontTwentySixthQuietBoth.lean)
before a return. A [polynomial on the closed disk](powergap/PowerGap/FrontProjected.lean)
then detects approximate scalar powers using fewer matrix entries
in each monomial.

**From twenty-six ranges to thirty-two.** At the next step the
polynomial would again have too high a degree. We interpolate
[on all the grids of roots of unity at once](powergap/PowerGap/GridJetTopPerturb.lean).
Controlling the Taylor coefficients makes the test accurate
even for very close returns. We also
[repeat the trace argument](powergap/PowerGap/FrontThirtySecondTailEnd.lean)
on the longer interval before applying the test on the shorter one.
Two earlier savings come from a
[sharper spectral cut](powergap/PowerGap/FrontThirtySecondSharpScale.lean)
and a bound on the
[energy in the exceptional directions](powergap/PowerGap/FrontThirtySecondRenewCharge.lean).

**The final four ranges of the explicit estimate.** Most powers of a word with a late scalar
return have very small projected trace. A few powers may themselves
return to a scalar early. We bound the
[sum of their absolute traces](powergap/PowerGap/FourierPadCycle.lean)
and [add an auxiliary list of roots of unity](powergap/PowerGap/FourierPadComplete.lean)
to cancel the corresponding Fourier coefficients up to rounding.
The [polynomial test](powergap/PowerGap/FourierPadEnd.lean) still
uses only the original matrix entries. The
[proof guide](powergap/README.md#using-the-estimate-on-smaller-spaces)
explains how this gives the
[rotation estimate](powergap/PowerGap/CadenceEntry.lean).

**The iteration.** The [starting estimate](powergap/PowerGap/CadenceExact.lean)
allows arbitrary centers. The [next estimate](powergap/PowerGap/UniformConclusion.lean)
uses that freedom on smaller subspaces. A change of base lets us
halve the remaining distance to four each time. In particular,
the [integer indices](powergap/PowerGap/UniformScale.lean) produce
$4-1/(8\cdot2^m)$ for each integer $m\ge0$. The thresholds can grow
with $m$. The [transfer](powergap/PowerGap/UniformBelow.lean)
turns these estimates into the group theorems and a single rate
for both bounds.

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

Add `--fresh` for a full kernel replay including dependencies. On machines
with a low memory map limit see [the alternative replay command](VERIFICATION.md#replaying-on-a-machine-with-a-low-memory-map-limit).
The [formal statement](powergap/PowerGap/Certificate.lean) and the
[proof of the full range](powergap/PowerGap/UniformAssemble.lean) can be inspected with

```lean
import PowerGap.Main
import PowerGap.UniformAssemble

#check Growth.Uniform.common_below_four
#check Growth.Uniform.uniform_rate
#check Growth.Uniform.common_diameter_rate
#print axioms Growth.Uniform.common_below_four
#print axioms Growth.Uniform.uniform_rate
#print axioms Growth.Uniform.common_diameter_rate

open BGT.Gap.Power

#print Certificate
#print endpoint
#print commonCoefficient
#check endpoint_eq
#check endpoint_above_three
#check packing_exact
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

From the repository root, `bash scripts/check-release.sh --fresh` runs the build,
axiom audit and full kernel replay. The [verification record](VERIFICATION.md)
explains how to identify and reproduce this milestone.
