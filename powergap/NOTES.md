# Additional results and source credits

The main logarithmic growth theorems and the checked exponent range
are in [Main.lean](PowerGap/Main.lean). The proofs below are covered by the same audit. The matrix question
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
[ExactPacking](PowerGap/ExactPacking.lean) directly. At each $t\ge600001$ put

$$
n=t^{300000},\qquad m=t^{260600},\qquad h=t^{560600}.
$$

Let $W$ be a finite set of orthogonal matrices in dimension at most $n$,
separated by more than $1/2000$ in operator norm. Suppose all words of
length at most $2^m$ in $W\cup W^{-1}$ are covered by at most
$2^{n^2}$ closed operator balls of radius $2^{-100m}$. The centers
can be arbitrary endomorphisms at pairwise distances greater than
$1/1000$. The conclusion of `packing_exact` is $|W|<2^h$.
See [RotationPacking](PowerGap/Rotations.lean).

[DimensionTransfer](PowerGap/DimensionTransfer.lean) converts this to the
common exponent $1+300000/260600$. The
[proof guide](README.md#where-the-exponent-enters) gives the rounding
inequalities and the explicit coefficient.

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

At step $i$ take $t$ least with $Nk_i\le t^{300000}$ using the
dimension multiplier $N$ in the proof guide. The bound
$4(2k+4)\le Nk_i$ ensures enough room for this cover.
Also $2^m\le J$, so the error is at most $2^{-100m}$. Finally,
$2^h\le J^{k_i}$. The estimate therefore excludes failure of the
inductive step for the compressed letters that arise from the
group action.

## Comparing product lengths

[LimitedPacking](PowerGap/LimitedPacking.lean) allows a separate
bound on the number of centers. [FixedScales](PowerGap/FixedScales.lean)
reduces the problem to ruling out $2^{u^{560600}}$ separated letters
with at most $2^{u^{560604}}$ centers at word length $P=2^{t^{260599}}$
and radius $P^{-100}$. Here $t$ is the original parameter and $u$
varies, but the actual dimension is at most $t^{300000}$ throughout.
For $r=280300$ and $0\le i\le19701$,
[PackingScale](PowerGap/PackingScale.lean) selects $u_i\ge t$ with

$$
t^{r+i}\le u_i^r\le 2t^{r+i}.
$$

Begin with $u_0=t$. Inductively keep at least $2^{u_i^{2r}}$
rotations which are actual words of length at most $P^i$ separated
at $1/2000$. Their products of length at most $P$ occupy more than
$2^{u_i^{2r+4}}$ original centers by the smaller covering result.
Select one product near each occupied center. The centers are separated
at $1/1000$ and the error is at most $1/4000$.
[Picking representatives](PowerGap/PackingStep.lean) therefore
retains the required separation for the next step. The inequality
$u_{i+1}^{2r}\le4t^{2r+2i+2}\le u_i^{2r+4}$ gives the count.
At the end $r+19701>300000$ and $P^{19701}\le2^{t^{260600}}$, so
the separated words outnumber the original centers.

The smaller problem permits a [late start](PowerGap/LateSelection.lean)
in the selection argument. Set $N=u^{300000}$, $b=u^{146500}$,
$J=N/b$, $z=2^{u^{99575}}$ and begin at depth
$i_0=\lfloor(N-t^{300000})/b\rfloor$. Each step costs at least
$b$ dimensions. Thus, at a depth $i$ reached by the argument,

$$
(J-i+2)u^{99575}\le t^{253076},\qquad
P\Delta_i\ge2,\qquad \Delta_i=3z^i/z^{J+2}.
$$

The first bound follows by [LateIndex](PowerGap/LateIndex.lean),
using $(J-i+2)b\le t^{300000}+3b$ and $u\ge t$.
[LateBudget](PowerGap/LateBudget.lean) converts it into the second.
For the nominal horizon $Q=2^{u^{254000}}$, the expansion proof
would give many words in relative letters of length $q$ separated
by more than $4q\Delta_i+2Q^{-100}$. Diameter two forces $2q\le P$.
[LateSlack](PowerGap/LateSlack.lean) allows lifting error
$3\Delta_i/4$ per letter, so $3q\Delta_i+2P^{-100}\le4q\Delta_i$
contradicts separation for two words with a common center.
This proves the reduction in [FastPacking](PowerGap/FastPacking.lean).

## A one-parameter obstruction

[Strong](PowerGap/Strong.lean) defines `LargeBlock t`.
The proof retains extra information from the selection step
to obtain the adjusted obstruction below. In this part write
$N=t^{300000}$ for the dimension bound, with word horizon
$2^{t^{254000}}$ and lower bound $t^{560600}$ on the number
of bits in the alphabet. The number of centers is bounded by $2^{t^{560604}}$.
For a labelled family of rotations define its price at width $\rho$
to be the least number of classes of operator diameter at most $\rho$
needed to cover the labels. [Budget](PowerGap/Budget.lean) keeps a
block of dimension $d$ and price $s$ under the condition

$$
s^{2N^2}\ \ge\ 2^{(Nd+N(d-r)_+)h}.
$$

Here $h$ is the initial log price in bits and $r$ the minimum
dimension of either child. At a split $d=a+b$ with $a,b\ge r$ we have

$$
(d-r)_+-(a-r)_+-(b-r)_+=r.
$$

The split therefore frees exactly $Nrh$ in the exponent, enough
to pay $w$ bits for a restriction whenever $2Nw\le rh$. This leaves
at least one child above its required price. [Selection](PowerGap/Selection.lean)
performs this operation with orthogonal approximants to the two
compressions, keeping input and output embeddings separately.
[TraceBlock](PowerGap/TraceBlock.lean) transfers the upper bound on
separated families of relative words to the selected block.

The resulting block has dimension at least $t^{260599}$ and price
at least $2^{t^{521199}}$. Even after losing $t^{406100}$ bits,
the relative rotations based at a retained label cannot preserve
both sides of an orthogonal splitting to the scheduled tolerance
if both dimensions are at least $t^{146500}$.

## Spectral cuts and averaging

The following two estimates give the spectral cuts and the averaging
procedure used in the selection of the scalar algebra.

[LocalCut](PowerGap/LocalCut.lean) applies to an adjusted family in
dimension $d$ that tracks a retained family with error $\delta$.
Rebase both families at the same label. Assume the original family
forbids a splitting to tolerance $\tau$ with both ranks at least $r$,
where $1\le r\le d$. Suppose a real symmetric $D$ commutes with
each adjusted relative letter to operator error $e$. For any $g>0$
such that

$$
d^2 e/g+4\delta\le\tau,
$$

there is an eigenvalue $c$ of $D$ and a spectral projection $P$ of
rank less than $2r$ with

$$
\|(I-P)(D-cI)\|\le dg.
$$

The construction in [Threshold](PowerGap/Threshold.lean) uses the
eigenvalue of index $r$ in increasing order, counting from one.
Among the $d+1$ adjacent intervals of length $g$ for the absolute
deviations, one has empty interior. The lower tail contains fewer
than $r$ indices by choice of the centre. The upper tail omits at
least $r$ indices, so its rank is also less than $r$ by the
no-splitting condition. [Spectrum](PowerGap/Spectrum.lean) bounds
the commutator of $P$ by $d^2 e/g$ using individual matrix entries.

[LawCost](PowerGap/LawCost.lean) proves a finite averaging estimate
for **any** finite alphabet of real rotations. Let $\rho,\epsilon>0$
and choose nonnegative integers $j,l,a,q$ with

$$
2+\rho\le 2^l\rho,\qquad j\epsilon\ge1,\qquad q\ge j(ld^2+a+1).
$$

One probability law on words $X$ of length at most $q$ works for
every letter $U$ and all nonnegative tests $F,G$ with $F\le B$ and
$F(V)\le G(W)$ whenever $\|V-W\|\le\rho$. It satisfies

$$
\mathbb E F(UX)\le (1+\epsilon)\mathbb E G(X)+\epsilon 2^{-a}B.
$$

[WeightedNet](PowerGap/WeightedNet.lean) and
[WeightedWords](PowerGap/WeightedWords.lean) maximize a weighted
packing with weight $(1+\epsilon)^{q-i}-1$ at length $i$. For every
positive test level, retain points below that level for $G$ and
adjoin translates of points reaching the level for $F$.
The resulting set is still separated. Maximality and summation
over test levels give the estimate.

[Means](PowerGap/Means.lean) handles averages in a Hilbert space.
[Reweighted](PowerGap/Reweighted.lean) also controls the change
of a normalized weighted mean under translation by a letter whose
inverse is available. In particular the length allowance is linear
in $j$ for fixed precision and dimension.

## Scalar blocks

[ScalarBlock](PowerGap/ScalarBlock.lean) proves a finite-dimensional
selection theorem with explicit error budgets in [Stages](PowerGap/Stages.lean).
Start with a family of rotations in dimension $n\ge 3r$.
Measure the size of any subfamily by its covering number at a fixed
diameter $\rho$. Assume that after a loss of at most $3w$ bits in this
size and rebasing at any retained letter, no subspace of dimension
and codimension at least $r$ is preserved along with its orthogonal
complement to tolerance $\tau$.

The conclusion allows up to two restrictions, each costing at most
$w$ bits and at most $r$ dimensions. The adjusted rotations commute
exactly with the members of one of the lists

$$
(I),\qquad (I,J),\qquad (I,J,K,JK).
$$

Here $J,K$ are orthogonal skew matrices with $KJ=-JK$ when both occur.
After any further restriction costing at most $w$ bits, rebase the
adjusted family at any retained letter. The theorem applies to every
contraction $Y$ commuting with these relative letters up to the current
test error $e$. With $g,\delta$ the spectral gap and error budgets in
the statement, the conclusion is

$$
Y=Y_0+Y_1+Y_2,\qquad
Y_0\in\mathrm{span}_{\mathbb R}(\text{list}),\qquad
\mathrm{rank}(Y_1)\le8r,\qquad \|Y_2\|\le4\delta .
$$

All matrix errors are in operator norm. All losses of covering number
are measured on the original labels, before any corrections. The
hypotheses on the budgets include $d^2(2e/g)+4a\le\tau$,
$dg\le\delta$ and $\sqrt{dg}\le\delta$ in current dimension $d$
with tracking error $a$.

[Alternatives](PowerGap/Alternatives.lean) first handles the symmetric
part by the median cut. A skew part commuting with a list unit becomes
symmetric on multiplication by that unit. A skew part anticommuting
with both $J,K$ commutes with $JK$. For a remaining skew component,
[SkewCut](PowerGap/SkewCut.lean) either gives a low-rank approximation
or produces a new imaginary unit on a large subspace.
[Adjust](PowerGap/Adjust.lean) compresses the letters to that subspace,
averages with conjugation by the new unit, and takes a polar factor.
This preserves the old unit, if present. The two embeddings in the
tracking estimate let us repeat the test using the original splitting
hypothesis.

## The adjusted obstruction

[ObtainReady](PowerGap/ObtainReady.lean) proves `ready_obstruction`.
The stronger form used here is `no_ready`. At each $t\ge600001$,
failure of the expansion property would produce an adjusted family
[`ReadyBlock t`](PowerGap/Ready.lean). The proof continues on this block.

Write $d$ for the new dimension. Then $t^{260598}\le d\le t^{300000}$.
The adjusted letters have price at least $2^{t^{521199}}$ at
diameter $3/10000$, even after the corrections and loss of columns.
[DensityBudget](PowerGap/DensityBudget.lean) also gives at least
$2d_0t^{260599}$ bits in the original selected dimension $d_0$.
The log loss is at most $t^{521197}$. Since $d\le d_0$,
the adjusted price still requires at least $dt^{260599}$ bits.
This pays for both the dimension-dependent code estimate and the lower bound on the variance used below.

The letters commute exactly with the scalar list. Every partition of their
labels into at most $2^{t^{406000}}$ classes has a nonempty cell
on which the scalar tests above work after rebasing.
[Cap](PowerGap/Cap.lean) also carries the upper packing bound for
relative words through the adjustments. Both restrictions on the
same family matter.

### Covariance on a pair of slots

Write $a$ for the tracking error of this block.
[FlatPair](PowerGap/FlatPair.lean) proves the following estimate.
Let $T\in(E\otimes E)\otimes F$ have norm at most one, where $E$
is the adjusted real Hilbert space and $F$ is any finite-dimensional
real Hilbert space. Write $R_1,R_{12}$ for the two row covariances,
obtained by flattening into the first slot or the first two slots
and multiplying by the transpose. Suppose that

- $d\|R_1\|\le10$,
- every contraction against a vector in $F$ is orthogonal to the
  scalar list in Hilbert–Schmidt inner product, and
- for each relative letter $U$ there is an orthogonal $W$ on $F$
  with $2\|T-(U\otimes U\otimes W)T\|\le a\,2^{t^{99350}}$.

Then $\|R_{12}\|\le2Ct^{-152500}$, where $C=t^{300000}/d$. In particular the estimate is
independent of the number of slots grouped into $F$.

Here is why the rank error is affordable.
[SpectralPeak](PowerGap/SpectralPeak.lean) isolates a nearly invariant
space of dimension at most $t^{152500}$ containing a unit vector $Y$
with large quadratic form if the bound fails.
[SingleRecord](PowerGap/SingleRecord.lean) records the orbit of
$Y$ after projection onto this space. At diameter $2^{-t^{253340}}$
the logarithmic cost is at most $(t^{253340}+3)t^{152500}\le t^{406000}$
bits by [RecordBounds](PowerGap/RecordBounds.lean). The cell can depend
on $Y$ because the scalar algebra was fixed first and the scalar test
holds on a cell of every partition within this budget.
Its low-rank part has Hilbert–Schmidt norm at most four, since a
scalar matrix and a matrix of rank at most $8t^{146500}$ make an angle
close to a right angle. Write $R_{12}=AA^*$ with $A$ the flattening
on the two slots. [PeakVector](PowerGap/PeakVector.lean) gives a vector
$z$ of norm at most one such that

$$
\langle R_{12}Y,Y\rangle = |\langle Y,Az\rangle|^2 .
$$

Take $z=A^*Y/\lVert A^*Y\rVert$ when the denominator is nonzero.
The scalar pairs to zero against $Az$ by the second assumption.
The first gives an operator norm bound $\sqrt{10/d}$ for $Az$
viewed as a matrix. [FlatTest](PowerGap/FlatTest.lean) and
[PairBudget](PowerGap/PairBudget.lean) bound the low-rank contribution
by $4\sqrt{80t^{146500}/d}$ and the tail by $4\sqrt d\,2^{-t^4}$.
[ScaledPair](PowerGap/ScaledPair.lean) divides the first estimate by
$\sqrt C$, using $146500+152500<300000$. Their sum is at most
$\sqrt C t^{-76250}$. Squaring gives $Ct^{-152500}$.
Thus no deletion of exceptional directions is needed for this estimate.

### Sampling a tensor with signs

[SampleMean](PowerGap/SampleMean.lean) proves a variance estimate for
any finite array of vectors $v_x$ with $\sum_x\|v_x\|^2\le1$.
Here $x$ ranges over $j$ coordinates in a finite alphabet.
Write $R=\sum_x v_x\otimes v_x$. In each slot take an independent
table of $m$ rows of independent uniform signs. Let $G_i$ be its
Gram matrix divided by $m$. Put

$$
Y=\sum_{x,y}\left(\prod_i G_i(x_i,y_i)\right) v_x\otimes v_y.
$$

Keep slot $i$ as part of the output, grouping its entries with the
vectors $v_x$, and form the corresponding row covariance.
Assume each such covariance has squared Hilbert–Schmidt norm at most
$\theta$. When $2j/m\le1/2$ there are sign tables satisfying

$$
\|Y-R\|_{\mathrm{HS}}^2\le (2j/m)\theta+2(2j/m)^2.
$$

The [fourth moment](PowerGap/GramMean.lean) is a finite average. The
[variance expansion](PowerGap/MultiGram.lean) groups terms by their
nonempty set of centered slots. On $k$ such slots the covariance
kernel has nonnegative entries and row sums at most $(2/m)^k$.
[MultiCut](PowerGap/MultiCut.lean) uses the hypothesis on $\theta$
for $k=1$. The other terms need only the total mass bound.

### Summing purities

For the sharper estimate suppose the distinguished space has
dimension $d$. Write $R_S$ for the covariance with the vector slot
and the slots in $S$ retained. Thus $R_\varnothing=R$.
Let $A_S$ be this covariance lifted by identities to the whole space.
By [BlockPurity](PowerGap/BlockPurity.lean) we have
$\langle A_S v,v\rangle=\mathrm{tr}(R_S^2)$.
Put $\delta=\|R\|$ and let $\Gamma$ mean transpose in the vector slot.

[FlippedNorm](PowerGap/FlippedNorm.lean) proves
$\|A_S^\Gamma\|\le\delta$ by applying Cauchy–Schwarz to the two
families of slices. When the sets $S_i$ are disjoint, the blocks
acting on all slots other than the vector slot commute between
factors. Thus the partial transpose reverses the order of this
particular product. Reversing the transpose costs at most $d$
by [TransposeBlocks](PowerGap/TransposeBlocks.lean). For $h=2,5$ see
[BlockProducts](PowerGap/BlockProducts.lean) and
[FiveCap](PowerGap/FiveCap.lean) for the resulting bound $d\delta^h$.

For sets $S,T$ of slots put $\omega=\|R_{S\cap T}\|_{\mathrm{HS}}$.
[CrossedBlocks](PowerGap/CrossedBlocks.lean) proves

$$
2\langle A_S f,A_T f\rangle
\le\omega\big(\langle A_S f,f\rangle+\langle A_T f,f\rangle\big).
$$

The calculation groups the slots into common, left only, right only
and remaining slots. The mixed contraction is a permutation of
the column Gram matrix of the common flattening, with squared
Hilbert–Schmidt norm $\omega^2$ by [CrossGram](PowerGap/CrossGram.lean).
Cauchy–Schwarz gives the inequality.

Let $\theta=t^{-152500}$ and $C=t^{300000}/d$. Suppose
$\|R_{\{i\}}\|\le2C\theta$ for all $i$. For $k=1,2$ write
$P=\sum_{|S|=k}A_S$. Let $x$ be a unit eigenvector at the norm
$\lambda=\|P\|$. Assign every position an independent uniform
color in $\{0,1,2,3,4\}$. Write $B_z$ for the sum over all $S$
monochromatic of color $z$ and put $p=5^{-k}$.
[PaintVariance](PowerGap/PaintVariance.lean) gives

$$
\mathbb E\|B_zx-p\lambda x\|^2
 =\sum_{S,T}(5^{-|S\cup T|}-p^2)\langle A_Sx,A_Tx\rangle .
$$

The coefficients are between zero and one and vanish for disjoint
sets. For singles only the diagonal survives, bounded by $2C\theta\lambda$.
For pairs the diagonal costs at most $\lambda$.
Each pair meets at most $2j$ others, with
$\omega\le\sqrt{2C\theta}\le Cw$ where $w=t^{-76200}$.
Thus [PaintPair](PowerGap/PaintPair.lean) bounds the variance
by $(1+2jCw)\lambda$.

Write $b\lambda$ for the corresponding variance bound. If
$\lambda>10^{20}b$, [PaintEnergy](PowerGap/PaintEnergy.lean)
gives one coloring such that $\|B_zx-p\lambda x\|\le\lambda/10^9$
in all five colors. Since $0\le B_z\le P$, replacing the five
factors from the right incurs at most $5\lambda^5/10^9$ error.
As $p\ge1/25$, [FifthProduct](PowerGap/FifthProduct.lean) and
[PaintProduct](PowerGap/PaintProduct.lean) give

$$
\lambda^5\le10^8\|B_0B_1B_2B_3B_4\|\le10^8j^{5k}d\delta^5 .
$$

All factors in each expanded term use disjoint sets of slots.
Consequently [PaintSum](PowerGap/PaintSum.lean) gives
$\lambda\le10^{20}b+100c$ whenever $10^5 j^{5k}\le d^4c^5$
and $\delta\le10/d$. For $j\le t^{98820}$ we may take $c=C\theta'$
for singles with $\theta'=t^{-140000}\ge\theta$ and $c=C$ for pairs, since $d^4C^5\ge t^{1200000}$.

For $k=3,4$ use the square of the sum on a top unit eigenvector.
[QuadruplePurity](PowerGap/QuadruplePurity.lean) uses
$\omega\le1$ on the at most $4j^3$ sets meeting each quadruple,
including the quadruple itself. Partial transpose for disjoint sets
then gives $\lambda^2\le4j^3\lambda+j^8d\delta^2$, hence
$\lambda\le5j^3$ since $100j^2\le d$.

For triples [DoubleMeeting](PowerGap/DoubleMeeting.lean) bounds the
number of triples sharing at least two positions with a given one
by $3j$. At most $3j^2$ triples meet it in exactly one position.
Use $\omega\le1$ in the first case and $\omega\le Cw$ in the
second. Hence [TripleIntersections](PowerGap/TripleIntersections.lean)
gives

$$
\lambda^2\le(3j+3j^2Cw)\lambda+j^6d\delta^2 .
$$

Set $g=t^{159000}$. Then $j\le g$, $j^2w\le g$, and
$100j^6\le t^{300000}g^2\le d(Cg)^2$. Consequently
$\lambda\le7Cg$ by [TripleScale](PowerGap/TripleScale.lean).

Testing the sums on $v$ gives bounds on the
total purities. With $v_0=t^{22620}\ge jw$, $m=t^{161680}$ and $\beta=2/m$,
[FifthVariance](PowerGap/FifthVariance.lean) and
[SeparateLists](PowerGap/SeparateLists.lean) give

$$
\begin{aligned}
 \mathbb E\|Y-R\|_{\mathrm{HS}}^2
 &\le (2\cdot10^{20}+100)\beta C\theta'+4\cdot10^{20} Cv_0\beta^2\\
 &\qquad{}+7Cg\beta^3+5j^3\beta^4+2(j\beta)^5 .
\end{aligned}
$$

The last term sums the geometric tail starting at order five.
After doubling, [SampleCost](PowerGap/SampleCost.lean) bounds the
result by $Ct^{-300517}$.
[SamplingScale](PowerGap/SamplingScale.lean) tracks $d^2 C=dN$.
After scaling both covariances by $d$, the squared error allowance
is therefore $d t^{-517}$.
[PairSample](PowerGap/PairSample.lean) uses the operator inequality
in [FlatSlice](PowerGap/FlatSlice.lean) as input.

We need a second property of the same sign lists. Add all the
coordinate vectors to each list. Let $A_z$ be the contraction of
the array against the row tuple $z$ from the enlarged lists,
using unnormalized rows. [RowContraction](PowerGap/RowContraction.lean)
identifies $Y$ with $m^{-j}$ times the sum of outer products
for the original lists. [PaddedEnergy](PowerGap/PaddedEnergy.lean)
computes the energy over the enlarged lists.

$$
m^{-j}\mathbb E\sum_z\|A_z\|^2=(1+1/m)^j\sum_x\|v_x\|^2\le2.
$$

The joint estimate in [SeparateLists](PowerGap/SeparateLists.lean) chooses lists with normalized
energy at most four and squared error at most twice the variance
bound. The numerical allowance above includes this factor of two.

### Excluding a flat harmonic tensor

[FlatHarmonic](PowerGap/FlatHarmonic.lean) proves `Sketch.no_flat`.
Take a family satisfying the adjusted obstruction in dimension $d$.
Let $T$ be a unit real tensor with a distinguished slot and
$j\le t^{98820}$ other slots. Suppose its row covariance $R$ in the
distinguished slot satisfies $d\|R\|\le10$. Suppose also that
contracting that slot and any one other slot against any member of
the scalar list gives zero. Then there is a relative letter $U$ with

$$
2\|T-U^{\otimes(j+1)}T\|>a\,2^{t^{99350}}.
$$

Here $a$ is the tracking error as above. The harmonicity assumption
uses only pairs involving the distinguished slot.
[SliceAction](PowerGap/SliceAction.lean) checks that all the regroupings
used to test pairs give the same displacement norm. The statement
also handles $j=0$.

The proof uses the sample $Y$ above. [ProbeCell](PowerGap/ProbeCell.lean)
records the images of the signed rows divided by $d$ to diameter
$2^{-t^9}$. This costs at most $dt^{260525}$ bits.
For a relative rotation within a cell, the change of a signed row
can be written using the extra basis rows. In each slot both
absolute row sums and absolute column sums of the change matrix
are at most $\epsilon=2^{-t^6}$. Since $j\epsilon\le 1/2$,
[RowSchur](PowerGap/RowSchur.lean) bounds both sums in the
difference of the product matrices by $2j\epsilon$.
[PaddedMotion](PowerGap/PaddedMotion.lean) weights the change
of each output vector by its original norm and uses the energy
bound for the enlarged lists. [RowMotion](PowerGap/RowMotion.lean)
also accounts for the displacement of the original tensor.
By [PaddedBudget](PowerGap/PaddedBudget.lean), on a retained
cell any two letters $V,W$ satisfy $\|(V-W)Y\|\le 2^{-t^4}$ if the
displacement test fails for every relative letter.
[TraceCost](PowerGap/TraceCost.lean) uses the median cut and trace
normalization to show $\|I-dY\|_{\mathrm{HS}}^2\le d t^{-508}$.
[TurnCut](PowerGap/TurnCut.lean) cuts the defect at $t^{-4}$.
The upper space has projection $P$ of rank $k$ with $kt^{500}\le d$.

### Rotating the tests

The law in [TurnLaw](PowerGap/TurnLaw.lean) has two properties.
Write $T_i=2^{t^i}$ and let $V$ be a random word in relative letters
of length $q$. The proof chooses the law at tolerance $a T_{99425}$.
It gives

$$
 (2q+1)aT_{99350}\le 1/T_{98840},\qquad
 \|g M g^*-M\|_{\mathrm{HS}}\le a T_{99500},\qquad M=\mathbb E VPV^*
$$

for every relative letter $g$. Thus the rotation is short enough to
preserve the test tensor to the required accuracy. The median cut
applies to the symmetric contraction $M$ and gives a scalar $\lambda$
and a space of dimension $r<2t^{146500}$ outside which the operator
error is at most $1/T_4$. Set $w=t^{50000}$. For any contraction
$X$, Cauchy–Schwarz and $(8r+2d/T_4^2)w^2\le d$ give

$$
 \left|\operatorname{tr}(X^*MX)-\lambda\|X\|_{\mathrm{HS}}^2\right|
 \le d/w.
$$

Testing first with the identity and then with $X$ gives the estimate
in [ProjectionMean](PowerGap/ProjectionMean.lean),

$$
 \mathbb E\|VPV^*X\|_{\mathrm{HS}}^2
 \le(k/d)\|X\|_{\mathrm{HS}}^2+(\|X\|_{\mathrm{HS}}^2+d)/w.
$$

Start at $X_0=I$. For $i<50$ choose a word $V_i$ with at most
the mean cost for $X_i$ and put $X_{i+1}=V_iPV_i^*X_i$.
Since $4kt^{480}\le d$ and $4t^{24000}\le w$, induction gives
$\|X_i\|_{\mathrm{HS}}^2\le dt^{-480i}$ through $i=50$.
See [RetentionBudget](PowerGap/RetentionBudget.lean).

For each $i$ record the images of the same signed rows under $UV_i$
for the original letters $U$. [RotatedCell](PowerGap/RotatedCell.lean)
keeps the covering number on the original letters, so one may retain
a cell and then subdivide it again. Every surviving difference $Z$
satisfies $\|Z-ZV_iPV_i^*\|\le 3/10^8$ by
[FineMovement](PowerGap/FineMovement.lean).
The errors add, giving $\|Z-ZX_{50}\|\le150/10^8$.
[TurnSpectrum](PowerGap/TurnSpectrum.lean) cuts $X_{50}^*X_{50}$ at
$t^{-4}$, retaining a projection $Q$ of rank $b$ with $bt^{23992}\le d$.
Then $\|X_{50}(I-Q)\|\le t^{-2}\le 10^{-8}$, so
$\|Z(I-Q)\|\le3/100000$.

Fix one anchor $A$ in this last cell. Each relative $W=A^{-1}U$
satisfies $\|(I-Q)(W-I)\|=\|(W-I)(I-Q)\|$ by orthogonality.
Thus the compression $QWQ$ suffices at the remaining resolution.
[TurnCover](PowerGap/TurnCover.lean) charges $21b^2$ bits to obtain
diameter $3/10000$. By [TurnPrice](PowerGap/TurnPrice.lean)
the fifty records and this last compression together cost at most

$$
 50dt^{260525}+21b^2 < dt^{260599},\qquad b^2\le dt^{252016}.
$$

[NoSample](PowerGap/NoSample.lean) gives the resulting contradiction
to the lower bound for the price.

This excludes one type of tensor inside an adjusted block. Further
arguments are required to exclude the block itself.

### One exceptional subspace

[ProjectionCapture](PowerGap/ProjectionCapture.lean) proves `Sketch.common` for the same
adjusted block. There is **one** subspace $Q$ of dimension at most
$t^{146500}$ such that the following holds for every orthogonal
projection $P$ of rank at most $t^{146500}$. Suppose

$$
\|PV-VP\|\le a\,2^{t^{99350}}
$$

for all relative letters $V$. Then every unit vector $x$ orthogonal
to $Q$ satisfies $\|Px\|\le2^{-t^{98930}}$. The dual estimate
bounds the distance to $Q$ of every unit vector in the range of $P$.
There is no bound on the number of projections tested.

The proof adds a violating projection to a running sum $S$ and
uses [Rayleigh](PowerGap/Rayleigh.lean) to cut the spectrum at
increasing thresholds. The new upper space has dimension at most
the sum of the two previous ranks. Rigidity brings it back down
to the original bound. [Energy](PowerGap/Energy.lean) controls the
number of steps. If a projection detects a missed unit vector at
level $\delta$, each addition raises a lower bound for

$$
\|I-A\|_{\mathrm{HS}}^2+\mathrm{tr}(A^*SA)
$$

by $\delta^2/4$, uniformly in $A$. Taking $A=0$ bounds the number
of additions by $4d/\delta^2$. [Exceptional](PowerGap/Exceptional.lean)
gives the general statement with all the required inequalities, and
[CaptureCost](PowerGap/CaptureCost.lean) verifies them for the block.

### Reducing the tensor order

For a projection $P$ on the distinguished slot, the terms with
different partner slots have inner products bounded by $1/d$ times
the input norms. Indeed one contracts first against the two projected
pair matrices, each of operator norm at most $1/\sqrt d$.
[CrossInsert](PowerGap/CrossInsert.lean) proves this estimate. For a
common partner slot the cost is $\operatorname{rank}(P)/d$ and there
are at most four choices. Summing the two kinds of terms separately
in [SlotRank](PowerGap/SlotRank.lean) avoids multiplying the rank
by the number of slots. For $l=t^{49420}$ and rank at most $t^{146500}$
we have $4000l^2t^{146500}\le d$. Thus
[SafeInserts](PowerGap/SafeInserts.lean) gives
$l\|P_1H\|\le \|H\|/20$ throughout the insertion space.

Write $Q$ for the exceptional subspace in the preceding argument.
Let $V$ be an admissible rotation. It fixes $Q$ pointwise.
[PathMotion](PowerGap/PathMotion.lean) gives a bound for the change of a
tensor under $V$ using one allowance for repeated reductions along each
path of the expansion. Write

$$
 B=2^{t^5},\qquad \lambda=2^{-t^{98930}},\qquad
 L_r=\lambda+(5/6)^r.
$$

For a tensor $T$ of order $q\le t^{98820}$ and norm at most one,
suppose the relative letters move $T$ by at most $\epsilon$ with
$B^r\epsilon\le a\,2^{t^{99350}}$. The claim is

$$
 \|(I-V^{\otimes q})T\|\le B^q L_r.
$$

Induct on $q$. The assertion is immediate for order zero.
For positive order distinguish one slot and project the difference
onto $Q^\perp$ in that slot. Let $m\le4q$ count the possible
pair insertions involving this slot. For the projected norm,
[BranchMotion](PowerGap/BranchMotion.lean) proves the stronger
bound $(16+36m) B^{q-1} L_r$ by induction on $r$. At $r=0$ use the
bound two.

A single removal splits off a sum of insertions and a residual tensor
of norm at most $2/3$, with a discarded term of projected norm at most
$\lambda$. In the difference, the discarded term costs at most
$2\lambda$. On the projected sum of insertions we drop the projection.
[PairBranch](PowerGap/PairBranch.lean) bounds the change of each
insertion by $6B^{q-1}L_r$. Indeed its input has norm at most six,
has displacement at most $2\epsilon$ and has two fewer slots.
Divide by six and use the smaller order with the **same** $r$.

Multiply the residual tensor by $3/2$ to normalize it. Its new
displacement is at most $B\epsilon$, which allows the same slot
estimate at $r-1$. The inequalities

$$
 L_{r-1}\le (6/5)L_r,\qquad
 2+6m+(4/5)(16+36m)\le16+36m
$$

close the induction. Summing over slots gives the claim by
[SlotProjection](PowerGap/SlotProjection.lean) and
$q(16+144q)\le B$.

[PathTransfer](PowerGap/PathTransfer.lean) takes $r=4t^{98930}$.
Then $(5/6)^r\le\lambda$ and $B^r\le 2^{t^{98936}}$.
One allowance covers the whole expansion. The initial displacement
$a\,2^{t^{99275}}$ suffices, and the final bound is $2^{-t^{98900}}$.

### Simultaneous moment comparison

[Design](PowerGap/Design.lean) constructs a probability law $\nu$
on words in the relative letters of the adjusted block. Its inverse
has the same distribution. There is a single exceptional subspace $Q$
of dimension at most $t^{146500}$. Let $V$ be any rotation commuting
with the scalar list and fixing $Q$ pointwise. For every product
$f$ of at most $t^{98820}$ real matrix coefficients between vectors
in the unit ball, the same law satisfies

$$
\left|\mathbb E_{X\sim\nu} f(X)-\mathbb E_{X\sim\nu} f(VX)\right|
 \le 2^{-t^{98900}}.
$$

The words have length at most $2q$, where $q\le 2^{t^{253300}}$
and $qa\le 2^{-t^{99125}}$. The control of the product $qa$
matters when comparing the adjusted words with the original ones.

[PathTransfer](PowerGap/PathTransfer.lean) proves the required change bound.
[MomentLaw](PowerGap/MomentLaw.lean) applies the result to the finite
average from [LawCost](PowerGap/LawCost.lean).
[SymLaw](PowerGap/SymLaw.lean) makes it reversible by taking the
product of a sample and the inverse of an independent sample.

[DesignBlock](PowerGap/DesignBlock.lean) constructs the required
design on the adjusted block at the same integer $t$.

### Differentiation of the moment comparison

[CayleyStep](PowerGap/CayleyStep.lean) takes a skew contraction $H$
which kills the exceptional space and commutes with the scalar list.
At step $s$ its Cayley rotation has operator distance at most $s^2$
from $I+sH$. [PolyTest](PowerGap/PolyTest.lean) controls matrix
coefficient products by duality. [FirstOrder](PowerGap/FirstOrder.lean)
tracks the first-order error. With $s=2^{-t^{98880}}$,
[PolyMean](PowerGap/PolyMean.lean) bounds the mean derivative in
absolute value by $2^{-t^{98860}}$ under the stated degree and cost
bounds.

Let $X,Z$ be contractions, put $Y=UZU^*$ and write $A_k=Y(XY)^k$.
[AlternatingWord](PowerGap/AlternatingWord.lean) and
[WeightedDerivative](PowerGap/WeightedDerivative.lean) give explicit
bounds for the derivative of $A_k$ under this rotation of $U$.
For $\tau$ the normalized real trace, an insertion $H$ is called
thin at cost $\epsilon$ if $|\tau(DH)|\le\epsilon$ for every
contraction $D$.

[LoopTest](PowerGap/LoopTest.lean) allows a residual $f$ built
from sums of products of two traces to act as the weight.
For contractions $B,S$, with $H$ thin at cost $\epsilon$ and
$BS$ thin at cost $\eta$, the bound in `Tangent.loop_average`
for $10k+17\le t^{98820}$ is

$$
\left|\mathbb E_U f(U)\tau(BS\,\partial_H A_k)\right|
\le 2^{-t^{98860}}+16(k+1)(k+2)\epsilon\eta .
$$

The two small factors come from distinct insertions in the
product rule. The mean square estimate for the residual then uses a
sum over appropriate skew generators and a bound for the contribution
of the exceptional space.

### A simultaneous sample for the trace recurrence

[SkewSum](PowerGap/SkewSum.lean) uses ordered pairs of coordinates and
$C_{ij}=(E_{ij}-E_{ji})/2$. Their sum satisfies

$$
\sum_{i,j} C_{ij} M C_{ij}
=\tfrac12\big(M^*-\mathrm{tr}(M)I\big).
$$

Take the four matrices $I,J,K,JK$, with zero entries allowed in this
list. Let $P$ project off the span of their images of the exceptional
space. [ProjectedSkew](PowerGap/ProjectedSkew.lean) uses the direction

$$
H_{ij}=\tfrac14\sum_S(PS)^*C_{ij}(PS).
$$

Only this direction needs to respect the partial rotation symmetry.
The other insertion in the test can stay equal to $C_{ij}$.
[Casimir](PowerGap/Casimir.lean) and
[TraceResidual](PowerGap/TraceResidual.lean) identify the resulting
sum with a residual up to controlled trace errors.

For $d$ the dimension and $r$ the exceptional dimension, write $f$
for the residual and $g$ for its approximation from the derivative.
[ResidualSquare](PowerGap/ResidualSquare.lean) keeps the error inside a square.

$$
\mathbb E f^2=2\mathbb E(fg)+\mathbb E(f-g)^2-\mathbb E g^2.
$$

The second term costs the square of the pointwise error. For the
first term take contractions $B,T$ and write
$G_{ij}=\tau(B C_{ij} T)$. [SkewCoefficient](PowerGap/SkewCoefficient.lean)
gives

$$
\sum_{i,j}G_{ij}C_{ij}=\frac{(TB)^*-TB}{2d}.
$$

Thus $\|\sum G_{ij}H_{ij}\|\le1/d$. For each fixed matrix $U$
the quantity $\sum G_{ij}\partial_{H_{ij}} f$ is the derivative
in this summed direction. The coefficients are held constant
at that point. This identity is used only after the product rule
has split the derivative of $G_{ij}f$ into two terms.
[JoinedTrace](PowerGap/JoinedTrace.lean),
[JoinedPowers](PowerGap/JoinedPowers.lean) and
[JoinedLoop](PowerGap/JoinedLoop.lean) bound the sum by
$16(k+1)(k+2)/d$ in absolute value. Multiplication by $8/d$ gives
the saving for the projected residual.

For the short unprojected calculation we only need the coarser
bound in [SharpTrace](PowerGap/SharpTrace.lean),
$$
\mathbb E f^2\le 1024(k+1)^2 (4(r+1)^2/d+1/c_0)/d .
$$

For the first trace only, take $c_0=1$. Here
[RankAllowance](PowerGap/RankAllowance.lean) uses
$4(r+1)^2/d\le t^{40000}$ since $r\le t^{146500}$ and
$d\ge t^{260598}$. We still have $2\cdot40810+40000<260598$.
[FirstMoment](PowerGap/FirstMoment.lean) also gives, for a symmetric
contraction $Z$ and a contraction $B$,

$$
\left|\mathbb E\tau(BUZU^*)-\tau(B)\tau(Z)\right|\le64(r+1)/d .
$$

For the long test write $\widehat S=PS$. Keep these matrices in both
factors of the product of traces, including the outer coordinate
test. Write $\widehat f$ for this residual. The sum over matrix
units now recovers precisely the projected main term. Only the
transpose term remains, giving the estimate in
[JoinedRule](PowerGap/JoinedRule.lean) and
[JoinedSample](PowerGap/JoinedSample.lean),

$$
\mathbb E\widehat f^2\le 1024(k+1)^2 (4/d+1/c_0)/d .
$$

Use $c_0=t^{220000}$ and $L=t^{98800}$. Sum the squares over $0\le k<L$,
rows $0\le m\le L$ with weight $4^{-m}$, all four coordinates and both
orientations, and multiply by $Lt^4$. The expected cost is at most

$$
16384 L^4 t^4(4/d+1/c_0)/d\le 1/2
$$

since $4\cdot98800+4<260598+220000$. The cost for the first trace at
length one with multiplier $t^{81620}$ also has mean at most $1/2$.
[ShieldedJoint](PowerGap/ShieldedJoint.lean) selects one atom at
which the total cost is at most one. The ordinary first trace has
error at most $2t^{-40810}$. The sum over $k$ of absolute projected
errors in each coordinate of row $m$ is at most $2^mt^{-2}$ by
Cauchy–Schwarz.

To read this estimate, use the induction hypotheses through column
$K<L$. For the four relevant rows, sum the absolute ordinary entries
through column $K$. They have respective bounds $1,2,2^m,2^{m+1}$.
Changing a single trace by inserting the projection costs at most
$e=4r/d$ by rank. Thus the product changes by a multiple of $e$ times
the absolute values of the original factors, plus a multiple of $e^2$.
In a single convolution the entries of each row occur only once.
The one new entry at column $K+1$ is bounded by one.
[ScreenRow](PowerGap/ScreenRow.lean) and
[ScreenRead](PowerGap/ScreenRead.lean) bound the total per coordinate
through $K$ by $2^m(t^{-2}+96Le)$. By
[ScreenBudget](PowerGap/ScreenBudget.lean) this is at most $2^m/t$.
The scalar is central, so using the real and imaginary coordinates
costs at most a factor of two. [LocalRecursion](PowerGap/LocalRecursion.lean)
uses precisely these initial segments in the induction.

The next step interprets these errors as scalar moment recurrences.

### Producing a word with controlled power traces

[ComplexTrace](PowerGap/ComplexTrace.lean) writes
$\sigma(X)=\tau(X)+i\tau(J^*X)$ for the two trace coordinates.
The other two coordinates vanish on matrices commuting with the
scalar list. For contractions commuting with the scalar list,
put $Y=UZU^{-1}$ for the simultaneous sample. This gives convolution
equations for

$$
A_{m,k}=\sigma(X^m(XY)^k),\qquad B_{m,k}=\sigma(Y^m(YX)^k).
$$

For example [LoopEquation](PowerGap/LoopEquation.lean) controls
the sum of absolute errors over $k<L$ in

$$
\sum_{i+j=k}\big(A_{0,i} A_{m,j+1}-B_{1,i} A_{m+1,j}\big)\simeq 0 .
$$

[AsymmetricMoment](PowerGap/AsymmetricMoment.lean) proves
$\sum_{k=1}^L |A_{0,k}|\le 1/100$ under the conditions

$$
|\sigma(X)|,|\sigma(Z)|\le 2/100,\qquad |\sigma(Z^2)|\le 6/100 ,
$$

when the two error budgets are at most $2^m/1000$ for every $m\le L$.
There is no additional constraint on $|\sigma(X^2)|$. In the
two orders, the upper bounds for the tail sums at $m=1$ are $6/100$
and $2/100$ respectively. Both orders use $(12/100)2^{m-2}$ for all $m\ge2$.

Take $Y=UX^{-1}U^{-1}$. The new word $XY$ has trace within
$2t^{-40810}$ of $|\sigma(X)|^2$ by
[CommutatorStep](PowerGap/CommutatorStep.lean).
While $|\sigma(X)|>1/100$, the deficit from one grows by a factor
of at least $201/200$ if it starts at least $t^{-40760}$. Each step
changes word length $n$ to at most $2n+4q$.

The first case below starts with a word of length two whose bias
is greater than $1/100$ and has deficit at least $t^{-40760}$.
One commutator gives real trace at least $t^{-1000}$, keeping that
deficit. Further steps preserve the real trace lower bound up to the
first time $|\sigma(X)|\le 1/100$.
Then use one further commutator $Z$ with
$|\sigma(Z)|\le 2/100$, $|\sigma(Z^2)|\le 6/100$.
[MixedDesign](PowerGap/MixedDesign.lean) now chooses a new sample $U$
for $X,Z$. The resulting word $W=XUZU^{-1}$ satisfies the tail bound.
By [ThirdBias](PowerGap/ThirdBias.lean),

$$
\tau(W)\ge \tau(X)|\sigma(X)|^2-4t^{-40810}.
$$

[BiasedWord](PowerGap/BiasedWord.lean) supplies the final mixed step
in the first case. In the second case below, the two trace bounds
already hold. One commutator produces the required tail bound and a
real trace of at least $t^{-39450}$ since $2\cdot19723<39450<40810$.
Either way [StartingLetter](PowerGap/StartingLetter.lean) gives
$W$ of length at most $t^{12228001}(q+1)$ with

$$
\tau(W)\ge t^{-39450},\qquad
\sum_{k=1}^{t^{98800}}|\sigma(W^k)|\le 1/100 .
$$

### Finding the starting letter and cutting the average

[SymmetricCode](PowerGap/SymmetricCode.lean) writes the coordinates of
a tensor power using multisets. For $M$ unit vectors in real dimension
$N$, write $s_{ij}$ for their inner products and $B=\binom{N+k-1}{k}$.
[GramCode](PowerGap/GramCode.lean) proves

$$
\sum_{i,j}s_{ij}^{2k}\ge M^2/B,\qquad
\sum_{i,j}s_{ij}^{2k+1}\ge0.
$$

Suppose $0<\theta\le1$ and $s_{ij}\le\theta$ for $i\ne j$.
Then $s_{ij}^{2k}(\theta+s_{ij})\le2\theta^{2k+1}$ off the diagonal.
For $s_{ij}\le-\theta$ the left side is nonpositive. Otherwise
$|s_{ij}|\le\theta$. Summing gives
$\theta M^2/B\le 2M + 2M^2\theta^{2k+1}$.

[SymmetricCost](PowerGap/SymmetricCost.lean) takes a single binomial
term in $(1+4\theta^2)^{N+k-1}$. If $k\ge2$ and
$8(N+k-1)\theta^2\le k$, then $4B\theta^{2k}\le1$. Thus
[OneSidedCode](PowerGap/OneSidedCode.lean) gives $M\le4B/\theta$.

[LinearCode](PowerGap/LinearCode.lean) applies this with
$N\le d t^{300000}$ and $k=d t^{260593}$. Take $\theta=t^{-19704}$ and normalize matrices in the Hilbert–Schmidt
norm. One can partition into at most $2^{dt^{260596}}$ clusters
whose members have inner product at least $\theta$ with the center.
Write $D$ for the set of relative letters. The
[trace alternative](PowerGap/TraceAlternative.lean) needed by
[StartingLetter](PowerGap/StartingLetter.lean) has two cases.

- Some $X\in D^2$ has $1/100<|\sigma(X)|\le 1-t^{-40760}$.
- Some $X\in D$ has $|\tau(X)|\ge t^{-19723}$, $|\sigma(X)|\le 2/100$ and
  $|\sigma(X^2)|\le 6/100$.

Assume both fail. Every relative $X$ above that real trace threshold
has either $|\sigma(X)|>1-t^{-40760}$ or $|\sigma(X)|\le 1/100$
and $|\sigma(X^2)|>1-t^{-40760}$. In either case, $X^2$ is within
$O(t^{-20380})$ of its scalar projection in normalized Hilbert–Schmidt norm.

Take a cluster from the first code and multiply its letters by
the inverse of its center. Record the complex trace of each square
to diameter $2^{-t^4}$. For $U,V$ in a common cell put $X=U^{-1}V$.
The scalar approximations to $U^2$ and $V^2$ agree up to $O(t^{-20380})$.
Cyclicity now shows that $\sigma(X)$ is real up to this error.
If $|\tau(X)|\ge t^{-19723}$, the scalar approximation to $X^2$
gives $1-\tau(X^2)\le t^{-628}$ by [PhaseCluster](PowerGap/PhaseCluster.lean).

[GraphVolume](PowerGap/GraphVolume.lean) uses the unit exterior product
$w_U$ of the vectors $(e_i,Ue_i)/\sqrt 2$. Then

$$
\langle w_U,w_V\rangle=\det((I+U^{-1}V)/2).
$$

The eigenvalues $a_i$ of the Gram operator of $(I+X)/2$ lie in
$[0,1]$. Their mean is $(1+\tau(X))/2$, while the mean of
$a_i(1-a_i)$ is $(1-\tau(X^2))/8$. Thus if the real trace passes
the absolute threshold but $|\sigma(X)|\le1/100$, at least $d/4$
eigenvalues are at most $t^{-628}$. This bounds the squared inner
product of the exterior products by $t^{-157d}$ in
[GraphDecay](PowerGap/GraphDecay.lean).

Use the [joint code](PowerGap/WedgeBudget.lean) with $k=d t^{260587}$
copies of the normalized rotation and $m=256t^{260587}$ exterior
copies. The rank bound is $\binom{d^2+k-1}k 4^{dm}$.
The factor $4^{dm}$ costs at most $t^{32k}$, absorbed by changing
the ordinary threshold $t^{-19707}$ to $t^{-19723}$. Also
$256\cdot156>2\cdot19723$. Hence after one more partition costing
at most $dt^{260591}$ bits, all relatives from the new center
have bias at least $1-t^{-40760}$.

[ScalarCluster](PowerGap/ScalarCluster.lean) bounds the remaining
cost, even with deficit $t^{-39410}$. The total is at most

$$
dt^{260596}+2(t^4+3)+dt^{260591}+32+40t^{260595}d<dt^{260599}
$$

bits. This contradicts the retained price and proves the alternative
in [AlignedLetters](PowerGap/AlignedLetters.lean).

[StartingLetter](PowerGap/StartingLetter.lean) therefore removes
the extra hypothesis in the word construction. For its output
$W$ let $L=t^{98800}$ and let $B$ average conjugation by
$W^j$ for $0\le j<L$. On the real tensor square,
[AdAverage](PowerGap/AdAverage.lean) gives

$$
\mathrm{tr}(B^*B)\le 2d^2/L .
$$

Put $e=\lfloor\log_t d\rfloor$ and $p=300010-e$. Then
$t^e\le d\le t^{e+1}$ by [BlockScale](PowerGap/BlockScale.lean).
[SparseAd](PowerGap/SparseAd.lean) obtains a subspace of dimension
at most $8t^{2e+2-98800}$ on whose orthogonal complement $B$ has operator
norm at most $1/2$. The same word has normalized real trace at least
$t^{-39450}$ and length at most $t^{12228001}(q+1)$.

### Counting in a small ball

Put $T_i=2^{t^i}$, $k=t^{2e-10}$ and $B=T_{p+11}$. Consider a short
relative word $U$ with displacement $A=U-I$ of operator norm $h$,
where $T_{98750}^{-1}\le h\le T_{p+17}^{-1}$. The span of the conjugates
of $A$ by the design atoms might have high dimension. We only need
to approximate the conjugates within $\epsilon h$, with
$\epsilon=T_5^{-1}$. Greedily add one outside this tolerance of
the previous span while possible.

[JetTable](PowerGap/JetTable.lean) shows that $k$ successful
additions would violate the packing bound. Indeed form all products
of the corresponding conjugate rotations, in order, with each
exponent in $\{0,\ldots,B-1\}$. The linear terms differ by more
than $\epsilon h$ by the last differing digit. The error per word
is at most $(kBh)^2$ by telescoping. The bounds in
[JetRoom](PowerGap/JetRoom.lean) and [DigitLength](PowerGap/DigitLength.lean)
give

$$
T_{99050}^{-1}+2(kBh)^2\le\epsilon h,\qquad
\mathrm{length}\le T_{99050}(q+1).
$$

Thus [DigitPacking](PowerGap/DigitPacking.lean) applies, since the
width is at most $T_{99050}^{-1}$ at that length and
$B^k=2^{t^{e+300011}}>2^{t^{560604}}$. The approximating span has
dimension less than $k$.

[AdResidual](PowerGap/AdResidual.lean) estimates the mean squared
distance to this span under random conjugation. Normalize $A$ by
$h$ and use the normalized Hilbert–Schmidt inner product. The test
has degree four. Preconjugation by an admissible rotation changes
the mean by at most $d^8/T_{98900}\le\epsilon^2$. For orthogonal field
lines in the good space, negate each line separately using a reflection.
Taking the two differences extracts four times the two rectangles
between these lines. The [grid argument](PowerGap/CrossGrid.lean)
moves the pair to all pairs from two disjoint lists of $t^{e-2}$
lines each. The copies have disjoint supports and there are at
least $2k$ of them. Bessel's inequality bounds their total squared
projection by $k$ times the common squared norm. Hence the two
rectangles have small norm.
[LocalRigidity](PowerGap/LocalRigidity.lean) bounds each entry
between orthogonal field lines by $h/T_4$ before normalization.

First partition the conjugators by a net of their conjugates.
[JointOrbit](PowerGap/JointOrbit.lean) makes the following count
separately in each cell. Take a net at radius $T_{p+20}^{-1}$
**within that cell** and translate each resulting cluster by the
inverse of its center. Since that center has a conjugate in the
same cell, each translated member commutes with the biased word
$W$ up to $2s_j$ in normalized Hilbert–Schmidt norm. Its normalized
vector $X$ therefore satisfies $\|B X-X\|\le 2Ls_j$ for the
conjugation average $B$ through $L=t^{98800}$ terms.

Let $P$ be the span of the exceptional space and its scalar
translates, with dimension $b\le4t^{146500}$, and $C$ the projection
onto its orthogonal complement. The operator $F=I-C\otimes C$
picks out the rows and columns meeting $P$.
[EdgeMoment](PowerGap/EdgeMoment.lean) uses the identity

$$
\operatorname{Tr}(F(V\otimes V))
 =(\operatorname{tr}V)^2-(\operatorname{tr}(CV))^2
 \le2b|\operatorname{tr}V|
$$

for orthogonal $V$. The identity holds even when $V$ moves $P$.
Apply it to differences of the powers in $\operatorname{Tr}(B^*FB)$.
The trace sum for $W$ gives $\|FB\|_{\rm HS}^2\le4bd/L$ by
[EdgeMass](PowerGap/EdgeMass.lean). The right singular space of $FB$
above $1/2$ thus has dimension at most $16bd/L\le d t^{47701}$.
Enlarge this space by at most $4d$ dimensions, using
[LineKernel](PowerGap/LineKernel.lean) to record the projection
of $C Zx$ onto the scalar line of $x$ for each vector $x$ in
an orthonormal basis of $P^\perp$.

Write a difference of two normalized vectors as $Z=Z_1+Z_0$,
where $Z_1$ is the projection onto the enlarged space. By
[EdgeRead](PowerGap/EdgeRead.lean),

$$
\|FZ_0\|\le\|Z\|/2+4Ls_j+2\|Z_1\|.
$$

Each tested column of $CZ_0C$ is orthogonal to its scalar line,
so we can test against its own unit direction. The local entry
estimate above controls the entries of $Z$ after translation.
[LineRead](PowerGap/LineRead.lean) yields
$\|CZ_0C\|\le d^2(2\|Z\|/T_4+\|Z_1\|)$.
Using $16Ls_j\le r_j$, $16d^2\le T_4$ and $64d^2/T_{98812}\le r_j$,
[JointSeparation](PowerGap/JointSeparation.lean) shows that
$\|Z_1\|<2/T_{98812}$ forces $\|Z\|\le r_j$.
Volume comparison in the enlarged space gives cost at most
$t^{98813}(d t^{47701}+4d)\le d t^{146515}$ bits.
[JointNet](PowerGap/JointNet.lean) can now apply the coarse
centralizer estimate to the retained centers.

### Comparing a biased family with one final net

[AlmostFixedCount](PowerGap/AlmostFixedCount.lean) projects onto
the subspace from the previous step. For conjugators separated by
$r$, the projected differences retain at least $r/4$ if their
conjugates lie within $\delta$ of a common conjugate and
$8L\delta\le r$. Thus
[CommutantCount](PowerGap/CommutantCount.lean) bounds the number
per cell by $2^{8\ell t^{2e+2-98800}}$ when
$1+r/8\le 2^\ell r/8$.

[NetPlateau](PowerGap/NetPlateau.lean) uses intervals of length
$N=t^{98739}$, namely $[2iN,(2i+1)N)$ for $0\le i\le39450$. Put

$$
N_j=2^{5j+t^{20200}}(q+1),\qquad
r_j=2^{-(2j+1)t^4},\qquad
s_j=2^{-(2j+2)t^4}.
$$

The logarithms of cardinalities use base two. At some step in
each interval the net size from length $N_j$ at resolution $r_j$ to length $32N_j$
at resolution $r_{j+1}$ grows by a factor at most $2^{d t^{201267}}$.
Conjugating the biased word and taking an $s_j$-net costs at most
that much again. Use $r=\max(r_j,T_{p+20}^{-1})$ and $\ell=t^{p+21}$
in the cell estimate. The total cost in bits is bounded by
$d t^{146515}+8t^{p+21+2e+2-98800}\le d t^{201267}$.
Here $p+21+2e+2-98800=e+201233$ and $t^e\le d$. The same
factor $d$ also occurs in the estimate for the covering number, since
$d t^{201267+98739}\ge t^{560604}$.

[LargeOrbit](PowerGap/LargeOrbit.lean) gives an $s_j$-separated
family $F$ of conjugates of length at most $3N_j$, with real
normalized trace at least $t^{-39450}$. A net $C$ at resolution
$r_{j+1}$ covers the words of length $32N_j$. Its size satisfies

$$
|C|\le 2^{2d t^{201267}} |F|.
$$

Each interval supplies its own $C$, fixed throughout its count.

### Increasing separation by signed products

The letters have a packing at $p_0=t^{-20000}$ with more than
$2^{d t^{260596}}$ members by [AlphabetSpread](PowerGap/AlphabetSpread.lean).
For the final variance estimate we need separation at the larger
radius $p=t^{-100}$. The argument below produces such a packing of
short words.

Fix $p_0\le\rho<p$ and put $r=\rho^2$. In one ball of radius $2\rho$
about a letter, translate by its inverse. Consider labels $X$ there,
pairwise more than $\rho$ apart. Write $x=X-I$ and use normalized
Hilbert–Schmidt norm. For a draw $U$ from the design, take
$T(Z)=UZU^\ast$ or $T(Z)=UZ^\ast U^\ast$ with equal probability.
The two signs give

$$
 Sx=-\tfrac12\mathbb E[Uxx^\ast U^\ast],\qquad S=\mathbb E T .
$$

In particular [SignedDrift](PowerGap/SignedDrift.lean) gives
$\lVert Sx\rVert^2\le16r^2$ by the symmetric linear test, whose
error is at most $t^{-80000}\le\rho^4$. The sign is chosen afresh
at each step.

Take $m=\lceil p/r\rceil$ independent draws. Write
$L=\sum_i(T_i-S)$ and $W(X)=\prod_i T_i(X)$. Then

$$
\begin{aligned}
\mathbb E\lVert Ly\rVert^2
  &=m(\lVert y\rVert^2-\lVert Sy\rVert^2),\\
\mathbb E\lVert L^\ast Ly\rVert^2
  &\le100m^2\lVert y\rVert^2,\\
\mathbb E\lVert W(X)-I-Lx\rVert^2
  &\le1000m^2r^2 .
\end{aligned}
$$

The first two estimates hold for every fixed $y$.
[GramBound](PowerGap/GramBound.lean) proves the fourth moment bound.
For the last bound, after a partial product $Y$ the error increment
has mean $YSx$ and second moment at most
$8r\lVert Y-I\rVert^2+64r^2$ by [SignedError](PowerGap/SignedError.lean).
[AccumulatedError](PowerGap/AccumulatedError.lean) gives the induction.

Round the products to a net of $M$ points of radius $p$, and subtract
the identity to obtain $z$. For a uniform subset of at least three
labels let $v=\mathbb E x$, $y=x-v$ and $P=80000m$.
[ScoreEstimate](PowerGap/ScoreEstimate.lean) finds a fixed batch of
draws for which the mean of

$$
 P^2(\lVert v\rVert^2+2\langle v,y\rangle)
 +2P(\lVert Ly\rVert^2-\lVert Lx-z\rVert^2)
 -\lVert L^\ast Ly\rVert^2
$$

exceeds $P^2(\lVert v\rVert^2+r/4000000+r/10000000)$.
On each fibre of $z$, [FibreScore](PowerGap/FibreScore.lean)
bounds the conditional mean above by
$P^2\lVert\mathbb E[x\mid z]\rVert^2\le4P^2r$.
Thus [SampleSelection](PowerGap/SampleSelection.lean) retains
at least a fraction $1/(10^8M)$ in a single fibre and increases
the squared mean by more than $r/4000000$.
[ShellAmplification](PowerGap/ShellAmplification.lean) bounds
the initial size by $3(10^8M)^{16000001}$. Every step restricts
the labels and uses the same word length and net.

At most $t^2$ doublings suffice to reach $p$. The bound for one
ball controls the ratio of packing numbers at adjacent scales.
With $M=2^{d t^{260588}}$, the combined bound would give at most
$2^{d t^{260593}}$ labels at the initial scale.
[LiftPacking](PowerGap/LiftPacking.lean) and
[CoarseLetters](PowerGap/CoarseLetters.lean) therefore give more
than $M$ words separated at $p$. Each product has length at most
$t^{40000}(4q+1)$, within the existing word ball.

### Conditional means

Use the inner product $\langle X,Y\rangle=\tau(X^\ast Y)$ and
its associated normalized Hilbert–Schmidt norm. For $A\subseteq F$
nonempty write $D$ for its mean and $a=\lVert D\rVert^2$.
By [RotationMean](PowerGap/RotationMean.lean), the initial score
$a(F)$ is at least $t^{-78900}$. Write $\delta=t^{-80000}$ and
suppose $|C|\le 2^k|A|$.

**A lower bound on the variance.** Set $p=t^{-100}$. Use the separated words from [CoarseLetters](PowerGap/CoarseLetters.lean). If $1-a\le p^2/32$,
[MeanVariance](PowerGap/MeanVariance.lean) places at least half
of $A$ in a subset of diameter at most $p/2$.
[MeanPacking](PowerGap/MeanPacking.lean) translates that subset
by the separated words. Distinct translates are more than $p/2$
apart, and points within a translate retain their original separation.
All of them round to distinct points of $C$. Thus
[CoarseCeiling](PowerGap/CoarseCeiling.lean) proves

$$
 k+1\le d t^{260588}\quad\Longrightarrow\quad
 1-a>p^2/32\ge t^{-201}.
$$

**Increasing the mean.** Put $M=D^\ast D$.
[MiddleLetter](PowerGap/MiddleLetter.lean) uses the linear estimate
for the conjugation law to choose a short word $U$ with

$$
\tau(MUMU^\ast)\le a^2+\delta .
$$

Choose independent uniform $X,Y\in A$ and put $Z_0=XUY^\ast$.
Write $L(W)=D+WDU^\ast$.
[MixedMean](PowerGap/MixedMean.lean) computes

$$
\mathbb E \langle X,L(Z_0)\rangle=2a,\qquad
\mathbb E\lVert L(Z_0)\rVert^2=2a+2\tau(MUMU^\ast).
$$

Round $Z_0$ to a point $Z\in C$.
[PairMatching](PowerGap/PairMatching.lean) proves that the first
coordinate determines the second in every fibre. Thus the conditional
distribution of $X$ is uniform on a subset $A_Z$ of size equal to that
of the fibre. The test

$$
2(1+a)\langle X,L(W)\rangle-\lVert L(W)\rVert^2
$$

has mean at least $2a(1+a)-2\delta$ for $W=Z_0$. By
[RoundedMean](PowerGap/RoundedMean.lean) it changes by at most
$6\delta$ on rounding, and its conditional mean given $Z$ is at
most $(1+a)^2a(A_Z)$ by completing the square.

[HeavyFibre](PowerGap/HeavyFibre.lean) controls the contribution
of fibres with $|C|>2^{2k+t^4}|A_Z|$. Together these have probability
at most $2^{-t^4}$. [MeanAscent](PowerGap/MeanAscent.lean) and
[DesignAscent](PowerGap/DesignAscent.lean) give a nonempty subset
$A'$ with

$$
 |C|\le 2^{2k+t^4}|A'|,\qquad
 (1+a)^2 a(A')>2a(1+a)-19\delta .
$$

**Iteration.** When $40000\delta\le a(1-a)$,
[ScoreOdds](PowerGap/ScoreOdds.lean) increases $a/(1-a)$ by
a factor of at least $1999/1000$. The initial lower bound on $a$
and the variance bound ensure this hypothesis as long as the cost
is affordable.
Each count in [TwoAscents](PowerGap/TwoAscents.lean)
uses $w\le59186$. In [AscentCost](PowerGap/AscentCost.lean) set

$$
 n_w=800\left(1+\left\lfloor\frac{\log_2(t^w)}{799}\right\rfloor\right).
$$

We have $(1999/1000)^{n_w}>t^w$ and $2^{n_w}\le t^{59310}$.
Indeed $1.999^{800}>2^{799}$ and $2^{799}\le t^{42}$, while
$(w+42)800\le59310\cdot799$. For $k_0=2d t^{201267}$ and
$k_{i+1}=2k_i+t^4$ one has, for $i\le n_w$,

$$
 k_i+t^4=2^i(k_0+t^4)\le d t^{59310+201268},\qquad
 k_i+20d\le d t^{260588}.
$$

### Induction on the trace exponent

Suppose the word has trace at least $t^{-e}$ with $e\le39450$.
The squared mean starts at $a\ge t^{-2e}$. If $2e+201\le59186$,
use $w=2e+201$. The final odds exceed $t^{201}$, contradicting
the variance bound by [SecondAscent](PowerGap/SecondAscent.lean).

Otherwise, put $w=59186$ and $l=\max(0,2e-w-2)$.
[FirstAscent](PowerGap/FirstAscent.lean) forces odds above
$t^{-l-2}$, so $a\ge t^{-l-3}$. Here $l+8<20380$ and
$2(l+4)<e-1$ since $3e+5<2w$ and $e-1>3000$.

Put $\beta=t^{-l-4}$ and $\xi=2^{-4d}$. Keep the $Y$ with
$\langle Y,D\rangle\ge a/2$. At least a fraction $a/2$ survive,
and every nonempty subfamily has squared mean at least $a/4$.
Thus some retained $X$ has average inner product at least $a/4$
against the retained family. Keep those with $\tau(X^\ast Y)\ge a/8$,
then sort by the scalar trace of $(X^\ast Y)^2$ as in the first
phase comparison. On the largest cell $B$ write $w_Y$ for the unit
graph vector of $X^\ast Y$ and put $H(Y,Z)=\langle w_Y,w_Z\rangle^2$.

[WeightedFrame](PowerGap/WeightedFrame.lean) and
[ProjectionRows](PowerGap/ProjectionRows.lean) give

$$
 \sum_{Y,Z\in B}\langle Y,Z\rangle H(Y,Z)
 \ge \frac a4\sum_{Y,Z\in B}H(Y,Z),\qquad
 \sum_{Y,Z\in B}H(Y,Z)\ge |B|^2/4^d .
$$

The first inequality follows by expanding the squared norm of
$\sum (Y-D/2)\otimes w_Y\otimes w_Y$. For the second, the graph
vectors lie in dimension at most $4^d$. Thus some row has at least
$\xi|B|$ entries with both $H(Y,Z)\ge\xi$ and $\tau(Y^\ast Z)\ge\beta$.
The five restrictions including the last scalar partition cost
at most $20d$ bits altogether.

If the trace alternative at threshold $\beta$ fails,
[GraphCluster](PowerGap/GraphCluster.lean) shows that these
relatives have scalar bias greater than $1-t^{-40760}$.
Indeed the small-bias case forces $H(Y,Z)\le t^{-d}<\xi$
by the phase comparison since $l+8<20380$. In the other case
[PhaseDiameter](PowerGap/PhaseDiameter.lean) supplies a cell
of diameter at most $p/2$ after the last scalar partition.
The same translate count as in the variance bound excludes this.

[HigherWord](PowerGap/HigherWord.lean) therefore gives a word of
trace at least $t^{-(e-1)}$ and the required power trace bounds.
For an index $z\le j<z+N$ its length is at most $t^{12228001}N_j$.
Since $t^{12228001}\le2^{t^4}$ and $N\ge t^4$, this fits before
index $z+2N$ by [RestartLength](PowerGap/RestartLength.lean).
The available range satisfies

$$
 z+(2e+1)N\le t^{98740}.
$$

This holds at $z=0$ because $78901\le t$. The induction uses
the same inequality with $z+2N$ and $e-1$. The new family
receives its own net and starts with the improved trace. Thus
a terminal count must occur. [OrbitExclusion](PowerGap/OrbitExclusion.lean)
rules out the design. [ExactPacking](PowerGap/ExactPacking.lean)
applies this contradiction at every integer $t\ge600001$.

## A supplementary argument with Gaussian tests

The proof above is complete. The remaining Gaussian argument
uses the stronger hypotheses in [CountingBlock](PowerGap/CountingBlock.lean)
and [PartOrbit](PowerGap/PartOrbit.lean), called `RichDesignBlock` and
`RichOrbit`. In particular the adjusted family must have at least
$d t^{293599}$ bits at the initial weak diameter, the orbit trace
must be at least $t^{-6425}$ and the net ratio at most
$2^{2t^{535060}}$. The following estimates explain the separate
Gaussian exclusion under those hypotheses.

The second selection in `Ready.weak_block` uses a higher rank threshold and allows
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

The relative endpoint in [Main](PowerGap/Main.lean) uses the same
[rotation estimate](PowerGap/ExactPacking.lean) as the absolute one.
[RatioGeometric](PowerGap/RatioGeometric.lean) proves the general transfer
`relative_of_rotation` with its precise hypotheses. In particular the
analytic comparison works from $51/25$ through $3$ for the indicated
rotation parameters. [RatioCertified](PowerGap/RatioCertified.lean)
specializes it to the actual endpoint. All smaller positive exponents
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
and Freddie Manners formalized in [Vtlean](../RESEARCH.md).
The files in this subproject use the [Apache 2.0 license](LICENSE).
