# Growth of finitely generated groups

We prove absolute and relative growth bounds with exponent

$$
\alpha=4+10^{-7}.
$$

The bounds hold for every finitely generated group that is not virtually
nilpotent. They also hold up to the diameter for every **finite anabelian
group**, meaning one with no abelian composition factors. This includes
all nonabelian finite simple groups.

[Theorem 1.6](paper/growth-gap.pdf#page=4) · [Main proof](paper/growth-gap.pdf) (314 pp) · [TeX](paper/growth-gap.tex) · [Lean](powergap/PowerGap/BeyondFour.lean) · [Verification](VERIFICATION.md)

[Finite-group supplement](paper/finite-groups.pdf) (23 pp) · [TeX](paper/finite-groups.tex) · [Lean](powergap/PowerGap/FiniteEndpoint.lean) · [General finite groups](#the-finite-groups-covered-by-the-argument)

## Growth and diameter

Let $A$ be any finite generating set of $G$. The ball $B_A(R)$ consists
of the elements represented by words of length at most $\lfloor R\rfloor$
in $A\cup A^{-1}$. Write $\Delta=\mathrm{diam}(G,A)$, with $\Delta=\infty$
for infinite $G$. All logarithms are natural.

**Growth.** There is an absolute constant $c>0$ such that

$$
\log |B_A(R)|>c(\log R)^\alpha,\qquad
\log\frac{|B_A(R)|}{|B_A(r)|}>c\left(\log\frac{R}{r}\right)^\alpha.
$$

The radii are real, with $r\ge1$ in the relative bound.

| Groups | Absolute growth | Relative growth |
| --- | --- | --- |
| [Not virtually nilpotent](powergap/PowerGap/BeyondBounds.lean) | $R\ge1$ | $2r\le R$ |
| [Finite anabelian](powergap/PowerGap/FiniteEndpoint.lean) | $1\le R\le\Delta$ | $2r < R\le\Delta$ |

The exponent applies to the logarithm of the radius. The stretched-exponential
lower bound in the Gap Conjecture remains open.

**Relative diameter.** For a finite anabelian group with $\Delta>2$,
taking $r=1$ and $R=\Delta$ gives the
[diameter bound](powergap/PowerGap/FiniteEndpoint.lean)

$$
\Delta < \exp\left[\left(c^{-1}\log\frac{|G|}{|A|}\right)^{1/\alpha}\right].
$$

The bound holds even with $|B_A(1)|$ in place of $|A|$. Put
$X=|G|/|B_A(1)|$. Since $1/\alpha<1/4$, the resulting bound grows more
slowly than every positive power of $X$. For nonabelian finite simple
groups this sharpens [Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3),
which gives $\Delta\le\max\lbrace C_\varepsilon,X^\varepsilon\rbrace$
for each $\varepsilon>0$.

The cutoff at two is necessary. Taking $A$ to be all of $\mathrm{Alt}(n)$
except one involution gives $\Delta=2$ but $X\to1$ as $n\to\infty$.

## The finite groups covered by the argument

For any finite group $G$, let

$$
m=\varepsilon(G)=\max_{N\triangleleft G}\exp(N/[N,N]).
$$

This is the largest order of a cyclic quotient of a normal subgroup of
$G$, including $G$ itself. It equals one precisely when $G$ is anabelian.

**Diameter.** For $\Delta>2$ the [same bound](powergap/PowerGap/NormalEndpoint.lean)
holds with an extra factor of $m$ outside the exponential.
Cyclic groups with one generator show that $m$ cannot be replaced by
$m^{1-\delta}$ for any fixed $\delta>0$.

**Growth.** Write $L(x)=\max\lbrace 1,\log x\rbrace$. In the same ranges
of radii as for finite anabelian groups, the
[finite-group theorem](paper/finite-groups.pdf#page=1) gives

$$
\log |B_A(R)|>c\cdot L(R/m)^\alpha,\qquad
\log\frac{|B_A(R)|}{|B_A(r)|}>c\cdot L\left(\frac{R}{mr}\right)^\alpha.
$$

**Families.** For a family closed under taking normal subgroups, the
[unscaled bounds](paper/finite-groups.pdf#page=4) hold with a constant
depending only on the family if and only if $\varepsilon(G)$ is bounded
on the family. The relative diameter bound alone forces this, even for
a single exponent greater than one. If the family is also closed under
quotients, it suffices to bound the orders of its cyclic members.

Taking the maximum over subnormal subgroups gives the same criterion,
since the family contains every such subgroup. For an individual group,
this maximum can exceed $\varepsilon(G)$ by an
[arbitrarily large factor](paper/finite-groups.pdf#page=22), even for
finite $p$-groups.

**What slow growth forces.** In any finitely generated group, suppose
the last relative growth inequality fails for some positive integer $m$
and $r\ge1$, $2r < R\le\Delta$. Put $u=\sqrt{R/(mr)}$. Then there is an
[element](paper/finite-groups.pdf#page=16) $x\in B_A(ru)$ whose order
in the abelianization of its normal closure $K$ exceeds $m$. Moreover,
$[K,K]\subseteq B_A(rmu)$ and $rmu < R$.
[The proof guide](powergap/README.md#finite-groups) gives the exact Lean statements.

## The common short series

In **any** finitely generated group, a single radius $R\ge1$ satisfying
$\log |B_A(R)|\le c(\log R)^\alpha$ gives a finite subnormal series
from $1$ to $G$. Each successive pair $H\triangleleft K$ satisfies at
least one of the following conditions.

- $K/H$ is finite and every coset meets $B_A(R^{1/10})$.
- $K/H$ is cyclic and some generator has a lift in $K\cap B_A(R^{1/10})$.

The [relative criterion](powergap/PowerGap/RatioComplete.lean) uses

$$
M_R=\log\frac{|B_A(R)|}{|B_A(1)|}\le c(\log R)^\alpha,\qquad R\ge2.
$$

It gives the same series with witness radius $\max(2,R^{1/10})$
and proves virtual nilpotence. A single set of at most $2M_R/\log R$
elements generates a finite-index subgroup after raising its elements
to any fixed positive integer power. For $R\ge1024$, if all elements of
$B_A(R^{1/10})$ have order at most $R^{1/16}$, that ball covers the group.

## Proof method

The earlier [rotation estimates](powergap/PowerGap/UniformAssemble.lean)
give every fixed exponent below four. Their thresholds depend on how
close the exponent is to four. To see the difficulty at four,
let $N$ be the logarithm of the working radius. For $\exp(N^4)$
orthogonal matrices of size $N^3$, the symmetric power argument
gives a pair with absolute normalized inner product at least
$N^{-1-\varepsilon}$ for any fixed $\varepsilon>0$ and large $N$.
Squaring this lower bound and gaining a factor $N$ makes it smaller.
[Theorem 1.6](paper/growth-gap.tex) uses one fixed choice of the earlier
estimates together with more information about the group.

* [Conjugation on subgroups](powergap/PowerGap/BeyondQuotients.lean)
  keeps the relative volume small while passing to a marking where
  short words can be detected by rotations.
* [An affine action](powergap/PowerGap/BeyondDescent.lean) gives a
  large family of words and a [count of pairs](powergap/PowerGap/BeyondAffinePairs.lean)
  whose difference has small order.
* [Two successive projections](powergap/PowerGap/BeyondTensor.lean)
  control the error in the moment estimate. After
  [matching the alphabets](powergap/PowerGap/BeyondNormalTests.lean),
  we can test these moments on the same differences.
* The first application of [polarization](powergap/PowerGap/BeyondPolarization.lean)
  starts with a projected trace of modulus at least $N^{-1.001}$.
  It gives a pair whose difference has order above $N^{.444}$ and
  whose projected trace has modulus at least $N^{-.772}$.
  A second application bounds the largest such modulus by
  $O(N^{-.823})$. These bounds are incompatible for large $N$.
  This rules out the [marked example](powergap/PowerGap/BeyondBounds.lean)
  that failure of the short-series criterion would produce.

For positive exponents up to $15/4$ there is an [explicit formula](powergap/PowerGap/ExactPacking.lean)
for the absolute coefficient. See the [proof guide](powergap/README.md#where-the-exponent-enters)
for the formula and the [iteration below four](powergap/README.md#the-iteration-below-four).

<details>
<summary>How the earlier rotation estimates cross three and approach four</summary>

**How the proof crosses three.** Write the exponent in the earlier argument
as $1+1/\gamma$.
In ambient dimension $n$, suppose the exceptional space has
dimension $n^a$ and the logarithm of the available word length on a
selected block is $n^s$.
Recording the entire exceptional matrix costs $n^{2a}$ entries. Together
with the cost of choosing the block and the initial trace estimate, this
would require $(1-\gamma)/2\le s\le (3\gamma-1)/2$.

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

</details>

The simple group deduction uses no classification. The last proper
subgroup of the series is normal in $G$, hence trivial. Since $G$ is
noncyclic, the short ball must cover all of $G$.

The proof builds on Sean Eberhard and Freddie Manners’ short-series
method and [Anish Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean).
[Proof guide](powergap/README.md) · [Source credits](powergap/NOTES.md#provenance)

## Building and checking

The Lean 4.36.0 build, axiom audit and [fresh kernel replay](VERIFICATION.md#verification-result)
passed on 1 January 2027. With Git and elan installed, run the following
from the repository root.

```sh
cd powergap
bash scripts/check.sh
```

Add `--fresh` for a full kernel replay including dependencies. On machines
with a low memory map limit see [the alternative replay command](VERIFICATION.md#replaying-on-a-machine-with-a-low-memory-map-limit).
To inspect the growth and diameter statements in Lean, use

```lean
import PowerGap.FiniteEndpoint
import PowerGap.NormalEndpoint

#check Growth.BeyondFour.endpoint
#print Growth.CommonEstimates.Bounds
#check Growth.FiniteGroups.anabelian
#print Growth.SubnormalBound.Ordinary
#check Growth.FiniteGroups.relative_diameter
#check Growth.NormalEndpoint.growth
#check Growth.NormalEndpoint.relative_diameter
```

The [verification record](VERIFICATION.md) identifies the checked commit
and gives instructions for repeating the full check from the repository
root with `bash scripts/check-release.sh --fresh`.
