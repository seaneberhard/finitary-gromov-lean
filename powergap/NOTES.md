# Additional results and source credits

> [!IMPORTANT]
> **Verification branch · Fresh kernel replay pending.** The Lean 4.36.0 build and axiom audit passed. This branch contains a candidate proof. The [last verified result](https://github.com/seaneberhard/finitary-gromov-lean/tree/611c4f294055034aa5809372280baa459969198e) gives every fixed exponent below four. See [how to run the check](../VERIFICATION.md#independent-check).

The common growth and relative diameter theorems are in
[BeyondFour](PowerGap/BeyondFour.lean). The [proof guide](README.md#passing-four)
explains how they use the earlier rotation estimates in
[UniformAssemble](PowerGap/UniformAssemble.lean). The explicit case
is in [Main](PowerGap/Main.lean). The proofs below are covered by the same audit. The matrix question
is stated with the full set of hypotheses needed for the conditional reductions.

## Low-rank approximation from a single ball

[Model.lean](PowerGap/Model.lean) proves `compression` for the proof in
[Main.lean](PowerGap/Main.lean).

Let $S$ be finite, symmetric, contain $1$, and satisfy $|S|\le L$. Write
$L=2^m\ge64$ and $T=L^{5020}$. For an integer $k\ge1$ suppose that

$$
8(k+1)m\le L,\qquad 2k+4\le L,\qquad |S^{16T}|<L^k,
\qquad S^{2T+1}\ne S^{2T}.
$$

There is a finite permutation window on $S^{16T}$ and a vector $v$
supported in $S^T$. Write $U_g$ for the translation in this window
and $b(g)=U_gv-v$. For uniform $s\in S$,

$$
\mathbb E_s\|b(s)\|^2=1,\qquad
\|\mathbb E_s b(s)\|\le L^{-5000},\qquad
\max_{s\in S}\|b(s)\|\le L.
$$

There is an orthogonal projection $Q$ of rank at most $2k+4$ with
the following bounds for every $s\in S$.

$$
\|U_sQ-QU_s\|_{\rm op}\le L^{-1600},\qquad
\|(I-Q)b(s)\|\le L^{-24}.
$$

The permutations implement actual left multiplication where the
window definition requires it. They can be arbitrary on the rest
of the finite set. Composition holds on the range of $Q$ for pairs of
words of length at most $T$. The proof uses the finite window, orbit,
marked walk, and spectral lemmas in Anish Gupta’s GrowthGap library.

| Stage | Lean files |
| --- | --- |
| Simultaneous linear and quadratic tests by minimizing a potential | [Minimum](PowerGap/Minimum.lean), [Test](PowerGap/Test.lean), [Point](PowerGap/Point.lean), [Form](PowerGap/Form.lean), [Select](PowerGap/Select.lean) |
| Finite wave propagation and normalization | [Wave](PowerGap/Wave.lean), [Smooth](PowerGap/Smooth.lean), [Ramp](PowerGap/Ramp.lean), [Block](PowerGap/Block.lean), [Source](PowerGap/Source.lean), [Reach](PowerGap/Reach.lean) |
| A scalar score at its maximum and the clipped trace estimate | [Score](PowerGap/Score.lean), [Peak](PowerGap/Peak.lean), [AtPeak](PowerGap/AtPeak.lean), [Probe](PowerGap/Probe.lean), [Charge](PowerGap/Charge.lean) |
| Rank and the original generator error from a triangular walk | [Clip](PowerGap/Clip.lean), [Tail](PowerGap/Tail.lean), [Retain](PowerGap/Retain.lean), [ScaleCut](PowerGap/ScaleCut.lean) |
| Combining the inequalities | [Retained](PowerGap/Retained.lean), [Model](PowerGap/Model.lean) |

The construction of the spectral cut adapts the calculations of
`GrowthGap.WalkTrace`, `GrowthGap.TriangleCut` and `GrowthGap.SquareUniform`.
The support and normalization arguments adapt the finite-window
calculations in `GrowthGap.WalkEscape` and `GrowthGap.WalkHarmonic`.
The new trace estimate also controls the omitted energy. This is
important when restarting the argument on another generating set.

## Matrix packing and the inductive step

Write $J=L_i$, $L=L_{i+1}=J^{10000}$ and $k=k_{i+1}$ as in the
[proof guide](README.md#where-the-exponent-enters). For the auxiliary
matrix statement take $K$ integral, so $k_i=K^i$.
The proposition `MatrixBound M K` requires the following inequality for
every $i\ge0$. Take a real Hilbert space of dimension at most $2k+4$ and
finite sets $I\in A\subseteq B$ of endomorphisms, where $I$ denotes the
identity. Assume that

- $|B|<L^k$,
- every $b\in B$ satisfies $(1-L^{-1599})\|v\|\le\|bv\|\le\|v\|$
  for every vector $v$,
- distinct elements of $B$ have operator distance greater than $1/1000$,
- each product of $J$ elements of $A$ is within operator distance
  $L^{-1599}$ of some element of $B$.

The required conclusion is $|A|<J^{k_i}$.
[ProductCover and OperatorPacking](PowerGap/Matrices.lean) give the
complete definitions. The one-scale bound follows from the dimension
of the endomorphism space and the disjoint-ball lemma
`BGT.Walks.norm_packing` in Gupta’s `GrowthGap.RotationPacking`.
It proves the matrix claim for $K=10000$ and $M\ge10^{12}$.
A larger exponent requires an improvement in how the long products
are counted.

### Accounting for the radius

The counterexample argument minimizes the cardinality of
$S^{D(w)}$ under the constraint $|S^{D(w)}|<2^w$ with
$D(w)=L^{5021}+wL$ and $w\le k\log_2 L$. At each step the target
witness radius is $2L^{5020}$. If a nonidentity element of length
at most $L$ is killed in a quotient, the quotient ball of radius
$D(w-1)$ has at most half the volume. On the kernel side, after the
conjugate and commutator steps, the new alphabet $Y$ satisfies

$$
Y^{2L^{5021}}\subseteq S^{2L^{5020}}.
$$

The latter ball is strictly smaller in a counterexample. The two
inductions use these separate strict decreases. They do not multiply
volumes of overlapping layers. [TwoSides](PowerGap/TwoSides.lean)
and [Discrete](PowerGap/Discrete.lean) implement the argument.
The construction uses Gupta’s `GrowthGap.ShortTower` and
`GrowthGap.ShortNormal`. The angular estimates adapt
`GrowthGap.SquareKernel`. The passage to operators uses
`GrowthGap.RotationPower`.

## A sufficient estimate for a strict gain

The proof uses the integer parameter in
[ExactPacking](PowerGap/ExactPacking.lean) directly. For $T_*=(2^{2^{100000}})^{167587200}$ and $t\ge T_*$ put

$$
n=t^{74767000},\qquad m=t^{27188000},\qquad h=t^{101955000}.
$$

Let $W$ be a finite set of orthogonal matrices in dimension at most $n$,
separated by more than $1/2000$ in operator norm. Suppose all words of
length at most $2^m$ in $W\cup W^{-1}$ are covered by at most
$2^{n^2}$ closed operator balls of radius $2^{-100m}$. The centers
can be arbitrary endomorphisms at pairwise distances greater than
$1/1000$. The conclusion of `packing_exact` is $|W|<2^h$.
See [RotationPacking](PowerGap/Rotations.lean).

[WideTransfer](PowerGap/WideTransfer.lean) and
[RatioGeometric](PowerGap/RatioGeometric.lean) convert this to the
explicit exponent $1+11/4=15/4$. The
[proof guide](README.md#where-the-exponent-enters) gives the rounding
inequalities and the explicit coefficient. The
[iteration](README.md#the-iteration-below-four) gives every fixed
exponent below four by varying the indices and the initial scale.
The [stronger group conclusion](PowerGap/BeyondFour.lean) uses a
single one of those estimates and the action on the labels.

The inverse condition is supplied by the original action. It is an
extra property of the compressed letters beyond the hypotheses of
`ProductCover`. The proof of the gain takes advantage of it. In the
notation of the matrix question, write $\epsilon=L^{-1599}$.
Each $X\in A$ has some $Y\in A$ with $\|XY-I\|\le\epsilon$.
[Polar](PowerGap/Polar.lean) gives an orthogonal $U$ within $\epsilon$
of $X$. Then $\|U^{-1}-Y\|\le 2\epsilon$.
[TraceProducts](PowerGap/TraceProducts.lean) proves the accumulated
error for symmetric words, giving a cover by $B$ at
$(2p+1)\epsilon$ for $p=J$. The old one-scale estimate gives
$|B|\le 2^{16(2k+4)^2}$.

At step $i$ take $t$ least with $Nk_i\le t^{74767000}$ using the
dimension multiplier $N$ in the proof guide. The bound
$4(2k+4)\le Nk_i$ ensures enough room for this cover.
Also $2^m\le J$, so the error is at most $2^{-100m}$. Finally,
$2^h\le J^{k_i}$. The estimate therefore excludes failure of the
inductive step for the compressed letters that arise from the
group action.

## Comparing product lengths

The rest of this section explains the preliminary estimate in
[PriorPacking](PowerGap/PriorPacking.lean). Its separated-center form
uses $n=t^{3000000}$, $m=t^{1506600}$, $h=t^{4506600}$. The
[next step](README.md#crossing-three) uses the arbitrary-center
form below and [a second bound](PowerGap/PaceOrbitExclusion.lean).
Neither requires any conclusion about the larger dimension.

For $Q=6000001+2^{2^{4070}}$ and $T\ge Q$ set $P=2^{T^{1506598}}$.
In [LocalPrior](PowerGap/LocalPrior.lean) take $u\ge T$.
Suppose a $1/2000$-separated alphabet in dimension at most
$T^{3000000}$ has all symmetric products through length $P$ covered
at operator radius $P^{-100}$ by at most $2^{u^{4506604}}$ balls.
Then its cardinality is less than $2^{u^{4506600}}$. There is no
separation assumption on these centers.

For $t\ge T_*$ take $T=t$. Set $r=2253300$, $j=746701$ and $l=759896$, so that
$l+j+1=1506598$ and
$2r=4506600$. Given the separated centers in the outer theorem,
apply this result at successive cardinality scales
$u_i$ with $t^{r+i}\le u_i^r\le 2t^{r+i}$, starting at $u_0=t$.
If the alphabet has at least $2^{u_i^{2r}}$ letters, its words
of length at most $P$ must occupy more than $2^{u_i^{2r+4}}$
centers, since the outer radius is smaller. Choose one actual
word near each occupied center. The new letters are separated
by more than $1/2000$ and their number suffices for scale $i+1$.
At the end $r+j>3000000$ and $P^j\le2^{t^{1506600}}$, a
contradiction. See [PackingScale](PowerGap/PackingScale.lean)
and [FixedScales](PowerGap/FixedScales.lean).

[SmallInitial](PowerGap/SmallInitial.lean) and
[InitialRescale](PowerGap/InitialRescale.lean) apply
[Pace](PowerGap/PaceOrbitExclusion.lean) directly in dimension at most
$u^{2694900}$. For higher dimensions
[ConvexSelection](PowerGap/ConvexSelection.lean) chooses a block
with many separated words per dimension. Write $e=\lfloor\log_u d\rfloor$
at dimension $d$. If the block splits, the price we can afford for a
record depends on the drop in the sum of the squared dimensions.
[VariableRecords](PowerGap/VariableRecords.lean) chooses how many
columns to record using that drop.

The logarithm to base two of the ratio between successive scales
is $u^{758615}$. There are $u^{747170}$ stages. For initial dimension
$d$ use the first applicable row of the following table.
[ReserveExpansion](PowerGap/ReserveExpansion.lean) reserves $u^v$
stages and gives at least $2u^g$ bits per dimension in the selected block.

| Initial dimension | $v$ | $g$ | Further selections, in order |
| --- | ---: | ---: | --- |
| $d>u^{2990907}$ | 743375 | 1506597 | [Longer](PowerGap/LongerSelect.lean), [Deep](PowerGap/DeepSelect.lean), [NextPass](PowerGap/NextPassSelect.lean), [LastPass](PowerGap/LastPassSelect.lean) |
| $d>u^{2954399}$ | 725041 | 1515690 | [NearLong](PowerGap/NearLongSelect.lean), [NearDeep](PowerGap/NearDeepSelect.lean), [NearNext](PowerGap/NearNextSelect.lean), [NearLast](PowerGap/NearLastSelect.lean) |
| $d>u^{2903898}$ | 699680 | 1552198 | [MidLong](PowerGap/MidLongSelect.lean), [MidDeep](PowerGap/MidDeepSelect.lean) |
| Remaining dimensions | 594723 | 1602699 | [LowLong](PowerGap/LowLongSelect.lean), [LowDeep](PowerGap/LowDeepSelect.lean) |

If the selected block has dimension at most $u^{1874380}$, take $x$
least with $x^{950001}\ge u^{1874390}$. The fine count is at most
$x^{2284092}$ bits. Each of the twelve selections in the table
uses a ratio $2^{x^S}$, with a different $S$ in each row of the
second table in Section 24.2. For the dimension index $q_0$ left
after the scalar cuts, the digit estimate uses

$$
2284088-2q_0+22<S-168<S-158<S-150.
$$

The first bound permits rounding and taking a fourth power at the
intermediate exponent $S-158$. The final inequality pays for the
resolution in [LongerFieldSquareRecord](PowerGap/LongerFieldSquareRecord.lean)
and its counterparts. The additional selections rule out all these
small blocks. [RankLength](PowerGap/RankLength.lean) and
[RankUpgrade](PowerGap/RankUpgrade.lean) account for the precision
changes using the actual starting dimension.

## Amplifying separation

[SpreadLetters](PowerGap/SpreadLetters.lean) produces a family of
short products of cardinality greater than $2^{d u^{1506409}}$ at
normalized Hilbert–Schmidt separation $u^{-100}$.
[SpreadJump](PowerGap/SpreadJump.lean) records a compression and
chooses a distribution of conjugators that works for all pairs
in one cell. Repeating the argument amplifies the separation.

The tensor estimate uses a number of orientations that varies with $e$.
With $m=\min(1960,\max(2,1+\lfloor(e-1506501)_+/780\rfloor))$,
[TurnBands](PowerGap/TurnBands.lean) takes rank exponent $390m-8$.
If $k$ is the remaining dimension then $k^2\le d u^{1506519}$.
[TurnPrice](PowerGap/TurnPrice.lean) bounds the cost of all records by
$m d u^{1506568}+21k^2<d u^{1506597}$ bits.

## Counting with the current trace bound

The preliminary intervals improve the trace of the starting word
until the ordinary argument can begin.
[WindowPayments](PowerGap/WindowPayments.lean) uses rows C1 through
C7 of the [table of estimates](README.md#the-rotation-bound) in
these intervals. A change of scale lets us use the bound for the
first row whose dimension allowance suffices.

For the ordinary argument put

$$
 i_0=\min(252625,\max(1000,\lfloor(e-2242000)_+/2\rfloor)).
$$

If $50<b\le 2i_0+16$, take $i=\lfloor(b-6)/2\rfloor$,
$c_i=1506099-3i$ and $w=2b+2-i$. A conjugacy cell costs at most
$d u^{c_i}$ bits. For $e<2242000$ the estimate follows directly
from [GapImages](PowerGap/GapImages.lean). For $e\ge2242000$ we
use the shorter packing estimate C1 on summands and combine the
restrictions as in [KernelUnion](PowerGap/KernelUnion.lean).
[GapStep](PowerGap/GapStep.lean) lets us reduce $b$ by one.

### The last interval

For $b\le50$ the charge is $d u^{1506045}$ bits.
For $e<2262350$ we again use the direct bound. In higher dimensions
[TermFees](PowerGap/TermFees.lean) applies C1 to the groups of
spectral components and C8 to the remainder. Their dimension bounds
are $2u^{e-757900}$ and $2u^{e-M}$ respectively. Below $e=2850000$
we take $M=378900$. From that point on, $M=500000$.

For the second choice the rank $r$ is at most $u^{2260000}$, so
$\epsilon=4r/d$ satisfies $u^{570000}\epsilon\le1$.
[BulkStrong](PowerGap/BulkStrong.lean) applies this to the entire sum
of excesses. The exponential part is at most one and twice the
other part is at most $u^{820000}\epsilon\le u^{250000}$.
Thus the whole sum is at most $u^{250000}$.
[BulkIndependent](PowerGap/BulkIndependent.lean) requires
$M+250000+3\le758000$, which holds with the larger choice of $M$.

[TermChain](PowerGap/TermChain.lean) first obtains small displacements
on the selected groups and then preserves this information while
treating the remainder.

### Rounding the number of steps

To achieve a gain greater than $u^w$,
[AscentCost](PowerGap/AscentCost.lean) takes
$a=\lfloor\log_2(u^w)\rfloor$ and
$N=\lfloor8000(a+1)/7999\rfloor+1$.
Bernoulli's inequality gives $(15999/8000)^{8000}\ge2^{7999}$.
Hence $(15999/8000)^N>u^w$. Also $7999N\le8000(a+2)$, so
$2^N\le u^z$ if $8000(w+42)\le7999z$.
In the last interval $w=2b+201\le301$ permits $z=350$.
The inequality $350+1506045+1<1506409$ leaves enough room to
compare the price with the separated family. See
[SecondAscent](PowerGap/SecondAscent.lean) and Section 24.6 of the
[paper](../paper/growth-gap.pdf).

## A supplementary argument with Gaussian tests

The proof above is complete. The remaining Gaussian argument
uses the stronger hypotheses in [CountingBlock](PowerGap/CountingBlock.lean)
and [PartOrbit](PowerGap/PartOrbit.lean), called `RichDesignBlock` and
`RichOrbit`. In particular the adjusted family must have at least
$d t^{293599}$ bits at the initial weak diameter, the orbit trace
must be at least $t^{-6425}$ and the net ratio at most
$2^{2t^{535060}}$. The following estimates explain the separate
Gaussian exclusion under those hypotheses.

This auxiliary implication keeps the dimension bound $t^{300000}$.
Its averaging hypothesis is `PlaneTest` in [PlaneAverage](PowerGap/PlaneAverage.lean).
It requires a bound on the rank of the exceptional space, a word length bound
and the linear mean estimate stated there. The main theorem does not use this
auxiliary implication.

The selection in `select_weak` uses a higher rank threshold and allows
a larger loss. [Fix](PowerGap/Fix.lean) proves that in this second
block one can prescribe up to $t^{254700}$ unit vectors and ensure
every relative word of length $q$ moves each vector by at most
$q\,2^{-t^{19525}}$. This leaves another $t^{567857}$ bits of
restriction before a splitting can occur with both dimensions at
least $t^{280668}$.

At a split of a block of dimension $d$ into dimensions $a,b$
with $a,b\ge r$, the potential releases $nrh$ in the exponent,
where $h$ is the reference log cover. Since $d\le n$, we can
allow at least $\lfloor rdh/(2n^2)\rfloor$ bits in this dimension.
[SplitPrice](PowerGap/SplitPrice.lean) keeps the larger of that
and the uniform allowance. For $m\le t^{254700}$ prescribed inputs
the cost including the further restriction is bounded by

$$
(t^{19525}+3)md+t^{567857}\le d t^{274260}
       \le \lfloor rdh/(2n^2)\rfloor .
$$

Here $r=t^{280668}$, $h=t^{593599}$ and $d\ge t^{293598}$.

[PlaneAverage](PowerGap/PlaneAverage.lean) transfers the trace
to a weak input space of dimension at least $t^{293598}$.
[PartOrbit](PowerGap/PartOrbit.lean) gives a family of words
of length at most $8N_j$, separated by $s_j$, whose normalized
compression traces are at least $t^{-6425}/2$. A **single** finer
net at length $32N_j$ has at most $2^{3t^{535060}}$ times as
many elements as this family.

[CountingBlock](PowerGap/CountingBlock.lean) retains the weak block,
the lifts of its relative words and the comparison with the final net.
The following argument excludes this stronger configuration.

### Testing one input at a time

[WeakObstruction](PowerGap/WeakObstruction.lean) reduces the remaining
task to a cap estimate on a single weak space. Write $b=t^{-6425}$,
$T=t^{254700}$ and $G=2^{t^{280730}}$. After fixing at most $T$
previous inputs, the current weak family still has covering number
at least $2^{dt^{293598}}$ in weak dimension $d$. Its no-splitting condition allows a further
restriction costing at most $t^{567857}$ bits.

The required estimate is
[BasisDisperses](PowerGap/DirectionalTest.lean). For each orthonormal
basis and all but a $1/16$ fraction of its vectors $x$, any finite
list of vectors $z_i$ of norm at most one admits a word $U$ of
allowed length such that

$$
\langle Ux,z_i\rangle\ge b/8
$$

holds for at most a $G^{-2}$ fraction of the list. The word may
depend on both the input and the list.

For each surviving family $\mathcal A$, choose a basis of the weak
input space using [BalancedBasis](PowerGap/BalancedBasis.lean).
For each unit basis vector $x$ it satisfies

$$
\sum_{V\in\mathcal A}\langle VLx,Lx\rangle\ge |\mathcal A| b/2 ,
$$

where $L$ is the input embedding. Indeed the sum of the differences
over any basis is nonnegative by [BasisAverage](PowerGap/BasisAverage.lean).
Choose a basis with the most zero differences. If there were a
negative difference there would be a positive one. Rotating these two
basis vectors would give another zero by continuity. Thus the estimate
holds on every vector of this basis, and **any** nonexceptional
input retains at least $1/G$ of the surviving family. [LiftTest](PowerGap/LiftTest.lean) converts the
cap estimate into a test on the original space. The centers that
pass lose a factor of at least $G^2$. The tests can depend on all
previous choices. [AdaptiveCount](PowerGap/AdaptiveCount.lean)
keeps every center that could cover a surviving product after
any future correction within the remaining motion budget. When
there are no corrections left, separation forces an injection
into the surviving centers, contradicting

$$
G^T=2^{t^{535070}}>2^{3t^{535060}}.
$$

[WeakLaw](PowerGap/WeakLaw.lean) constructs a finite distribution
supported on words of allowed length. Its near-invariance estimate
has an explicit additive error small enough for exponential
reweighting.

[GaussianReach](PowerGap/GaussianReach.lean) proves a sufficient
condition for the cap estimate. For a standard real Gaussian $g$,
it suffices to reach within $b/16$ of some multiple $a g$ with
$|a|\, t^{140370}<b/16$ outside an exceptional set controlled
by a nonnegative function of mean at most $1/4$. Both signs are
allowed. [GaussianPeak](PowerGap/GaussianPeak.lean) and
[PeakCount](PowerGap/PeakCount.lean) give the exact Gaussian
calculation and the finite list count. The proof below produces
the required words.

### A clipped Gaussian direction

[LossTarget](PowerGap/LossTarget.lean) reduces the cap condition
to a continuous choice of orbit means $f(g)$ supported on the
finite word law. For $d$ the weak dimension set

$$
z=\frac{g}{\max(\sqrt d,\lVert g\rVert)},\qquad
u=f(g)-\langle f(g),z\rangle z.
$$

[CappedLoss](PowerGap/CappedLoss.lean) uses the rescaled vector
$h=u/\max(t^{-6440},\lVert u\rVert)$. It suffices for all but
a $1/16$ fraction of any given basis to admit such a choice with

$$
\mathbb E_g\left(t^{12880}(1-\lVert f(g)\rVert^2)+\lVert h\rVert^2\right)
 \le t^{-2}.
$$

At a point where this loss is at most $1/t$, one has
$\lVert u\rVert\le t^{-6440}$.

[TruncatedAxis](PowerGap/TruncatedAxis.lean) makes $z$ globally
Lipschitz, including at zero. [Transverse](PowerGap/Transverse.lean)
bounds the radial component of $u$ by
$\left|\lVert g\rVert^2-d\right|/\sqrt d$.
[MeanHit](PowerGap/MeanHit.lean) and
[AverageLoss](PowerGap/AverageLoss.lean) extract a supporting
atom from the loss estimate.

The proof uses the finite exponential tilt from
[ExponentialLaw](PowerGap/ExponentialLaw.lean). The log potential
has a supporting plane at every input. The first and second
moments of the tilted law change by at most four times the
maximum change in log weights. The second moment has a nonpositive
monotonicity pairing with the quadratic penalty, as proved in
[UtilityOrder](PowerGap/UtilityOrder.lean).
[Cooling](PowerGap/Cooling.lean) gives the fixed point argument
for Lipschitz maps with this property.

### The common penalty

Let $L=t^{900000}$ and let $h$ be the closest point to $g$ in
the ball of radius $L$. For input $x$ from the chosen basis the
log weight on a rotation $V$ is

$$
L\left(\langle Vx,h\rangle-\langle M,(Vx)(Vx)^*\rangle\right).
$$

Write $C(M)$ for the second moment of $Vx$ under the tilted law,
averaged over $x$ and $g$.
[MeanPenalty](PowerGap/MeanPenalty.lean) constructs $M=L C(M)$
using the contraction from the preceding step.
[PenaltyShape](PowerGap/PenaltyShape.lean) gives

$$
\lVert C(M)-I/d\rVert_{\mathrm{HS}}\le 2/d .
$$

This works for one common penalty. The output for any particular
basis vector may have a different covariance. For the transverse
residual $u$ of the conditional mean,
[CovarianceBound](PowerGap/CovarianceBound.lean) proves that every
fixed subspace $Q$ satisfies

$$
\mathbb E_{x,g}\lVert P_Q u\rVert^2\le 8\dim(Q)/d.
$$

[RotatedMean](PowerGap/RotatedMean.lean) bounds the change in the
penalty under a rotation letter.
[PenaltyRotation](PowerGap/PenaltyRotation.lean) shows that the
conditional mean and its transverse residual are approximately
equivariant at every Gaussian input. At each basis vector the
residual covariance commutes with the letters to within
$\delta_k 2^{t^{102}}$, where $\delta_k$ is the weak error scale.
This permits the spectral cut used in the next step.

### A single input

[RadialField](PowerGap/RadialField.lean) proves that the rescaled
field $h$ is approximately equivariant as well.
[WeakMedian](PowerGap/WeakMedian.lean) cuts the covariance of
$h$ at each basis input separately. Each
cut produces an exceptional subspace $T$ of dimension at most
$2t^{280668}$. [WeakCapture](PowerGap/WeakCapture.lean) gives
one subspace $Q$ of at most the same dimension with
$\lVert P_T P_{Q^\perp}\rVert\le 2^{-t^{10}}$ for every cut.
This permits the average bound on $Q$ to control the exceptions
even though they vary with the input.

[CappedCut](PowerGap/CappedCut.lean) applies the average bound for
the original field $u$ to the subspaces chosen using $h$. Outside
at most a $1/16$ fraction of the basis this gives

$$
\mathbb E\lVert P_T u\rVert^2\le t^{-12920},\qquad
\mathbb E\lVert P_T h\rVert^2\le t^{-40}.
$$

From now on write $f=P_{T^\perp}h$, $C=\mathbb E ff^*$ and
$a=\mathbb E\lVert f\rVert^2$. Then
[ProjectedField](PowerGap/ProjectedField.lean) controls the
equivariance of $f$ globally. [ScalarBounds](PowerGap/ScalarBounds.lean)
and [SelectedMoment](PowerGap/SelectedMoment.lean) give

$$
\left(\frac{a}{d}-2\cdot 2^{-t^4}\right)P_{T^\perp}
 \le C\le \frac4d I,\qquad
 \lVert C\rVert_{\mathrm{HS}}^2\le\frac4d .
$$

[OneInput](PowerGap/OneInput.lean) reduces a possible failure
of the rotation estimate to a single unit input with these
properties and mean capped loss greater than $t^{-2}$. The next two
steps control the length deficit of the tilted mean and the
residual energy $a$. If the average deficit
of squared length is at most $t^{-12888}$, then this input
must have $a>t^{-3}$.

### Length of the tilted mean

[ForcedEnergy](PowerGap/ForcedEnergy.lean) verifies the length
estimate for every unit input. The resulting transverse energy
satisfies $a>t^{-3}$ in any remaining obstruction. Its covariance
on the retained subspace has lower bound $Yt^{-300004}I$, where
$Y=a t^{3}>1$.

Here is the reason for the length estimate. Before clipping, let
$Y=Vx$ under the tilted law at $g$, let $m(g)$ be its mean, and
let $F(g)$ be the log partition function divided by $L$.
For an independent standard $h$,
[TiltDeviation](PowerGap/TiltDeviation.lean) applies Jensen's
inequality to the positive part of the centered change in log
weight. [WickIdentity](PowerGap/WickIdentity.lean) and
[FirstAbsolute](PowerGap/FirstAbsolute.lean) give

$$
16\,\mathbb E_h|\langle y,h\rangle|\ge\lVert y\rVert^2
\qquad (\lVert y\rVert\le2).
$$

Apply this with $y=Y-m(g)$. The mean of the right side is
$1-\lVert m(g)\rVert^2$.
[GaussianDeviation](PowerGap/GaussianDeviation.lean) bounds this
deficit by the expected change in $F$ in the direction $s h$.
The law of $g+s h$ is that of $\sqrt{1+s^2}\,g$, so the average
change is at most $s^2d$ by the Lipschitz bound. In all,

$$
Ls\,\mathbb E_g(1-\lVert m(g)\rVert^2)
 \le 32(Ls^2d+1).
$$

[LengthDeficit](PowerGap/LengthDeficit.lean) bounds the additional
loss from clipping by $d/L$. Choosing $s=t^{-450000}$ gives the
claimed squared-length deficit of at most $t^{-12888}$.
We now exclude this much energy in the retained transverse field.

### Testing the transverse residual

For a field $u$ and a linear map $X$ the next test is

$$
\mathbb E_g\,\langle u(g),Xg\rangle^2.
$$

[LinearProbe](PowerGap/LinearProbe.lean) bounds this by two for
the uncut transverse residual when $X=I$, using the exact
variance $2d$ of the squared Gaussian radius.

[RotationVariance](PowerGap/RotationVariance.lean) compares
the unclipped potential $F$ at $g$ and any fixed rotation of $g$.
Insert an independent standard vector $h$. The path
$g\cos v+h\sin v$ has a velocity independent of its position.
[QuarterTurn](PowerGap/QuarterTurn.lean) samples it in $d$
equal steps from $g$ to $h$. At each step the supporting planes
at the two ends bound the squared increment. Summing gives

$$
\mathbb E\,|F(Ug)-F(g)|^2\le 620.
$$

For a skew map $X$ with $\lVert X\rVert^2\le\varepsilon<1$,
[SkewMotion](PowerGap/SkewMotion.lean) corrects each of
$I\pm X$ to a rotation within $3\varepsilon$. Combining both
signs in [SkewEstimate](PowerGap/SkewEstimate.lean) bounds
the test on the unclipped mean by $1280+18\varepsilon^2d$.
[SkewSmall](PowerGap/SkewSmall.lean) rescales the skew map
and includes the clipping error. The test on the uncut
transverse field is at most $t^{-119997}$ for $sI+X$ when
$X$ is skew and $|s|,\lVert X\rVert\le t^{-137000}$.

### Fixed probes on a subfamily

Let $f$ denote the retained field. Suppose a subfamily has lost at most
$t^{567857}$ bits of cover size and $D$ has Hilbert–Schmidt norm at
most one. If $D$ commutes up to the prescribed error with all the
relative letters based at one member of that subfamily, then
[`Selected.probe_cell`](PowerGap/FixedProbe.lean) proves

$$
\mathbb E_g\,\langle f(g),Dg\rangle^2\le t^{-12920}.
$$

Only the symmetric part needs the subfamily rigidity assumption.
Its spectral median leaves low rank and a small error after a scalar
is removed. [ScalarProbeFit](PowerGap/ScalarProbeFit.lean) controls
the size of that scalar from the Hilbert–Schmidt bound. For the skew
part [ProbeParts](PowerGap/ProbeParts.lean) cuts off the large singular
values, compressing on both sides to preserve skew symmetry.

[ProbeTail](PowerGap/ProbeTail.lean) tests each normalized nonzero
row of $D$ against a Gaussian vector. For any continuous field $v$
in the unit ball, this gives

$$
\mathbb E\langle v(g),Dg\rangle^2
\le \lVert D\rVert_{\mathrm{HS}}^2
(t^4\mathbb E\lVert v(g)\rVert^2+2t^{-300000}).
$$

[ProjectedProbe](PowerGap/ProjectedProbe.lean) treats the small skew
part $X$ differently. Write $P=P_T$ and $Q=I-P$. Then

$$
\langle f(g),Xg\rangle =
 \langle h(g),QXQg\rangle+\langle f(g),XPg\rangle .
$$

The first term uses a skew map on the full rescaled field.
Its mean square costs at most $t^{12880}$ times the corresponding
estimate on $u$. The second map has rank at most $\dim T$.
For the scalar $sI$ the cost of replacing $f$ by $h$ is at most
$s^2\dim T$ in squared mean, and $|s|\le t^{-146797}$.
[SmallProbe](PowerGap/SmallProbe.lean) handles the low-rank
pieces by projecting the field onto their ranges.

### The mixed covariance

For the same retained field put

$$
B=\mathbb E_g\, (f(g)\otimes g)(f(g)\otimes g)^*.
$$

[`Selected.mixed_op`](PowerGap/MixedBound.lean) proves
$\lVert B\rVert\le t^{-12918}$ in operator norm. A unit matrix
in a high eigenspace need not itself be fixed by the original
family. The proof proceeds in three steps.

1. [MixedMotion](PowerGap/MixedMotion.lean) controls the commutator of
   $B$ with the tensor action. [MixedSize](PowerGap/MixedSize.lean)
   bounds its squared Hilbert–Schmidt norm by $t^{156405}$ using
   the fourth moment of a scalar Gaussian and the output covariance.
2. If the claimed bound fails, [UpperWitness](PowerGap/UpperWitness.lean)
   cuts the spectrum just above $t^{-12919}$ along a gap. It gives
   an almost invariant subspace of rank at most $t^{188000}$
   and a unit vector in it with quadratic form above $t^{-12919}$.
3. [MixedCell](PowerGap/MixedCell.lean) records the actions on the
   subspace within the allowed cost of $t^{567857}$ bits. In the
   retained cell the unit vector represents a nearly fixed matrix.
   Its Gaussian test is at most $t^{-12920}$ by the preceding result.
   [MixedForm](PowerGap/MixedForm.lean) identifies that test with
   the quadratic form, a contradiction.

### The second Gaussian degree

Set $M_g=f(g)f(g)^*$ and put $C=\mathbb E M_g$. In an orthonormal
basis write $T_{ij}=\mathbb E[(g_i g_j-\delta_{ij})M_g]$ and
$V=\sum_{ij}\lVert T_{ij}\rVert_{\mathrm{HS}}^2$. The squared norm of the
degree-two part of $M$ is $V/2$.
[`Selected.degree_two`](PowerGap/SecondDegree.lean) proves $V\le a t^{-8500}$.

Here are the main steps.

* [QuadraticRecovery](PowerGap/QuadraticRecovery.lean) and
  [QuadraticBessel](PowerGap/QuadraticBessel.lean) give the exact
  normalization and the Bessel inequality for Hilbert space valued
  fields. [QuadraticCopies](PowerGap/QuadraticCopies.lean) pairs the
  centered quadratic form with $M_g$. Replacing the centering by
  an independent copy and rotating both inputs gives the bilinear
  contraction $Z(x,y)=\sum_{ij}x_i y_j T_{ij}$.
* For a rectangular matrix series $A(g)=\sum_i g_i A_i$,
  [GramSeries](PowerGap/GramSeries.lean) bounds the expected fourth
  trace by the sum of the squared Hilbert–Schmidt norm of
  $\sum_i A_i^{\ast}A_i$ and twice that of $\sum_i A_i A_i^{\ast}$.
  [DoubleSeries](PowerGap/DoubleSeries.lean) uses this twice, first
  on $Z$ with $y$ fixed, then on the rectangular map with blocks
  $\sum_j y_j T_{ij}$ stacked vertically.
* [SingletonBound](PowerGap/SingletonBound.lean) bounds the column
  Gram sum by $8/d$ in operator norm. [MixedEntries](PowerGap/MixedEntries.lean)
  identifies the adjoint in the row estimate using $B$ and $C$.
  [WeightedQuadratic](PowerGap/WeightedQuadratic.lean) combines
  the two bounds. At threshold $s>0$, the cost of the small
  part of the pairing is at most $2s\lVert f(g)\rVert^2$ pointwise.
  Its expectation is at most $2sa$. With $s=t^{-8501}$ this gives

$$
V\le 2sa+60s^{-3}t^{-25836}V.
$$

The coefficient of $V$ on the right is at most $1/2$.

### Correlations at small parameter

For a continuous even field $H$ in the unit ball of a Euclidean space,
remove its mean and its quadratic projection. Call the result $G$.
Write $K(r)=\mathbb E\langle G(x),G(rx+ay)\rangle$ for independent
standard vectors and $r^2+a^2=1$ with $a>0$.
[CorrelationSplit](PowerGap/CorrelationSplit.lean) gives the exact
identity for the covariance of $H$. Its quadratic contribution
is $r^2 V/2$ and the remainder is $K(r)$.

[SmallCorrelation](PowerGap/SmallCorrelation.lean) gives a first
bound on the remainder,

$$
|K(r)|\le (r/a)^4\,\mathbb E\left[\lVert x\rVert^4\lVert G(x)\rVert\right].
$$

The constant here can depend on the dimension. The proof uses
[TranslateGaussian](PowerGap/TranslateGaussian.lean) to shift $y$
by $u=rx/a$. With $v=\lVert u\rVert^2/2$ and $w=\langle u,y\rangle$,
the symmetric density has the elementary lower bound

$$
\exp(-v)\cosh w\ge (1-v)(1+w^2/2).
$$

The lower polynomial integrates to $1-v^2$. This bounds the
$L^1$ distance from the density to $1+w^2/2-v$ by $2v^2$.
[AverageExpansion](PowerGap/AverageExpansion.lean) identifies
the resulting polynomial in $x$. Its pairing with $G$ integrates
to zero by [OrthogonalTests](PowerGap/OrthogonalTests.lean).

### Sampling on a small subspace

A preliminary fourth-order bound with an unspecified finite
constant suffices. [NoiseSquare](PowerGap/NoiseSquare.lean) gives
$K(r)^2\le K(r^2)$ by conditioning two Gaussians on a common
Gaussian component and using the energy bound for the remainder.
Since $|K(r)|/r^4$ is bounded for $0<|r|\le 1$, taking its supremum
gives $|K(r)|\le r^4$ by
[FourthBootstrap](PowerGap/FourthBootstrap.lean).

Let $P$ be a standard Gaussian matrix with $m$ columns.
Apply the even part of $H$ to $Pv$ for all $2^m$ normalized sign
vectors $v$, and denote the average by $R$. For a pair of directions
the correlation is their inner product. Its second and fourth moments
are $1/m$ and at most $3/m^2$ when the directions are chosen
independently and uniformly. Hence
[SignedVariance](PowerGap/SignedVariance.lean) gives

$$
\mathbb E\lVert R-\mathbb EH\rVert^2
\le \frac{3}{m^2}+\frac{V}{2m}.
$$

### Four successive samples

Write $T$ for the original exceptional space and let $H$ be a
subspace of $T^\perp$ with $\dim H\le d t^{-j}$. The first round
uses $H=T^\perp$ and $j=0$. Later rounds use $j=1650,3300,4950$.
For the field $P_H f$ the mixed covariance bound is unchanged.
Indeed the probe $X$ in the mixed test becomes $P_H X$, whose
Hilbert–Schmidt norm is at most that of $X$.
[RestrictedField](PowerGap/RestrictedField.lean) also bounds the
mean square by $4\dim H/d$. Consequently
[RestrictedDegree](PowerGap/RestrictedDegree.lean) gives
$V_H\le4t^{-8500-j}$ for the projected field.

With $m=t^{293589}$ columns in each round the variance is at most
$t^{-302001-j}$. Choose a Gaussian matrix of Hilbert–Schmidt norm
at most $t^{300000}$ whose projected signed sample $N=P_H R P_H$
satisfies

$$
\lVert N-P_H C P_H\rVert_{\mathrm{HS}}^2\le t^{-302000-j}.
$$

This is [RestrictedVariance](PowerGap/RestrictedVariance.lean).
Take $\lambda=t^{-5}/d$. On $H$, the covariance is bounded below
by $2\lambda$ since $a>t^{-3}$. The squared error above is at most
$\lfloor d t^{-j-1650}\rfloor\lambda^2$ by
[ResidualRank](PowerGap/ResidualRank.lean).
[RestrictedLower](PowerGap/RestrictedLower.lean) therefore gives a
subspace $G\le H$ of codimension at most $d t^{-j-1650}$ in $H$
on which the form of $N$ is at least $\eta=t^{-300005}$.

Use $Z=NG$ and pass to $H'=H\cap Z^\perp$.
Since $N$ is injective on $G$, the new dimension is at most
$d t^{-j-1650}$ by [ResidualGeometry](PowerGap/ResidualGeometry.lean).
Only the range of the input matrix has to be recorded at this
step. After four rounds record the final remainder as well as $T$.
The total dimension of the record $W$ is at most

$$
2t^{280668}+4t^{293589}+d t^{-6600}\le t^{293590}.
$$

### Recovering a rotation

Let $D$ be a relative letter minus the identity. Suppose
$\lVert D|_W\rVert\le2^{-t^4}$. For a unit vector $x$ let
$z=P_{W^\perp}D^{\ast}x$. Then $\lVert z-D^{\ast}x\rVert\le t^{-2000000}$,
and every signed input $g$ satisfies
$|\langle f(g),z\rangle|\le t^{-789997}$ by
[TestMotion](PowerGap/TestMotion.lean) and
[AdjointSample](PowerGap/AdjointSample.lean).

Initially $z\in T^\perp$. If $\lVert P_{H^\perp}z\rVert\le\epsilon$
with $\epsilon\ge t^{-789997}$ in a round, then
$|\langle P_H f(g),z\rangle|\le2\epsilon$.
Choose $w\in G$ with $Nw=P_Zz$. The lower form bound gives
$\eta\langle Nw,w\rangle\le\lVert P_Zz\rVert^2$.
Completing the square at each signed input gives

$$
2\eta\langle Nw,z\rangle-\eta^2\langle Nw,w\rangle\le4\epsilon^2.
$$

Thus $\eta\lVert P_Zz\rVert^2\le4\epsilon^2$ by
[CapturedNorm](PowerGap/CapturedNorm.lean) and
[TrialTest](PowerGap/TrialTest.lean).
Using the decomposition into $H^\perp$ and $Z$,
[ResidualMotion](PowerGap/ResidualMotion.lean) can pass to the
next round with error at most $t^{160000}\epsilon$.
Starting at $t^{-760000}$ gives a final error at most $t^{-120000}$.
As $z$ is perpendicular to the recorded remainder, this bounds
$\lVert z\rVert$. Hence $\lVert D\rVert\le1/10000$.

[FourSamples](PowerGap/FourSamples.lean) bounds the recording cost
at diameter $2^{-t^4}$ by $(t^4+3)t^{293590}d\le d t^{293595}$ bits.
The lower bound on the same covering number is $d t^{293598}$ bits.
[RotationTheorem](PowerGap/RotationTheorem.lean) obtains this separate contradiction. Its theorem `gaussian_exclusion` concerns the stronger hypotheses.

## Relative growth and the cost of ascent

Let $A$ generate $G$, put $S=\{1\}\cup A\cup A^{-1}$, and set

$$
M_R=\log\frac{|B_A(R)|}{|S|},\qquad U=\max(2,\lfloor R^{1/10}\rfloor).
$$

The explicit relative bound in [Main](PowerGap/Main.lean) uses the same
[rotation estimate](PowerGap/ExactPacking.lean) as the absolute one.
[RatioGeometric](PowerGap/RatioGeometric.lean) proves the general transfer
`relative_of_rotation` with its precise hypotheses. In particular the
analytic comparison works from $51/25$ through $4$ for the indicated
rotation parameters. [RatioExact](PowerGap/RatioExact.lean)
specializes it to $15/4$. All smaller positive exponents
use the same positive coefficient, by monotonicity at large radii and
a separate bounded-radius argument.

Here is how the denominator is retained.

1. [RatioOverlap](PowerGap/RatioOverlap.lean) takes a power $P=S^r$
   with $|PS|\le3|P|/2$. For any nonnegative function on $P$ and each
   $s\in S$ we can find $y,ys\in P$ with both values at most eight
   times the mean. This controls every letter in the wave argument.
2. [RatioSignals](PowerGap/RatioSignals.lean) averages once more
   before taking the maximum. Linear tests are read on rectangles
   of size $|P|^2$. [RatioTrace](PowerGap/RatioTrace.lean) uses
   the walk one step after a maximum to get at least $|P|/2$ distinct
   quadratic tests at low energy. The dimension estimate therefore
   costs only the logarithm of the ratio.
3. [RatioTower](PowerGap/RatioTower.lean) keeps the same set of short
   conjugates in every derived layer. The kernel contains a large
   set of differences. This bounds the size of the quotient marking.
   A second, denser set, selected on displacement alone, pays for the
   larger radius of the new subgroup problem by
   [RatioRestart](PowerGap/RatioRestart.lean).
4. In the separated case [RatioModel](PowerGap/RatioModel.lean)
   counts centers in the space of endomorphisms. The long-product
   estimate then gives an absolute bound at a smaller scale.
   [RatioBridge](PowerGap/RatioBridge.lean) applies the discrete
   absolute criterion at that scale.
5. [RatioRankBound](PowerGap/RatioRankBound.lean) uses $U^7$ digits
   per infinite cyclic step, giving at most $2M_R/\log R$ power generators.
   [RatioDiameter](PowerGap/RatioDiameter.lean) counts only the steps
   where the orbit of a fixed coset grows. The stabilizer can be any
   subgroup. [RatioOrderInduction](PowerGap/RatioOrderInduction.lean)
   combines this count with a return using the displacement coordinates.
   See [RatioOrderRange](PowerGap/RatioOrderRange.lean) for the two
   permitted ranges of radii and element orders.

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
  such that for every integer $p\ge1$, raising each to the power $p$
  gives generators of a finite-index subgroup. The more general `ascent`
  separates the base of the digit code from the witness length. For base $q$, each
  independent step costs at most $3(q-1)L$ in radius.
* [Grid.lean](PowerGap/Grid.lean) proves `growth_short_series`.
  If $H$ has a series short at $L\ge2$ and is not virtually nilpotent,
  the choices $q=2^t$ and $m=t2^t$ yield, for $X=R/L\ge400$,

  $X(\log X)^2 \le 1{,}254{,}400\left(\log\frac{|S^R|}{|S|}\right)^3$.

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
The derived subgroup $G^{(d)}$ is infinite, finitely generated and perfect.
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
layers in use, where $C^p$ denotes the subgroup generated by the powers $x^p$ for $x\in C$.
Define $T_p(C)=C^p[H,C]$ and $F_i(C)=[A_i,C]$. For normal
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
gives generators of $\langle S\rangle^{(k)}$
at length at most $2m4^k-m$. If this derived subgroup is
finite-by-nilpotent, `finite_down_test` uses a larger budget to prove
virtual nilpotence and a bound on power rank.

[Quartic.lean](PowerGap/Quartic.lean) gives the resulting growth
estimate. Assume $\langle S\rangle$ is not virtually nilpotent but
$\langle S\rangle^{(k)}$ is finite-by-nilpotent. For every real
$1600\le X\le D/4^k$, `growth_derived` proves

$$
X(\log X)^2 \le 36{,}966{,}400\left(\log\frac{|S^D|}{|S|}\right)^4 .
$$

The specialization `soluble_growth` uses Mathlib's derived series and
assumes $S$ generates $G$ and $G^{(k)}$ is finite.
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
[RatioComplete](PowerGap/RatioComplete.lean) proves the uniform bound
above two for the logarithm of the ratio to the size of the marking.
Its proof uses the absolute criterion after passing to a smaller scale.

## Provenance

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The disjoint ball calculation in `VolumeCost` adapts
`BGT.Walks.norm_packing` from `GrowthGap.RotationPacking`.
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
and Freddie Manners, formalized in the
[earlier Vtlean project](https://github.com/seaneberhard/finitary-gromov-lean/blob/5b62b5de10d05961477a30c6c83302bc04b7ca55/RESEARCH.md).
The files in this subproject use the [Apache 2.0 license](LICENSE).
