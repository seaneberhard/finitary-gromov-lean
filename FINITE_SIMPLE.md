# The finite simple group theorem

## Statement

Write $D=\operatorname{diam}(G,S)$ for the undirected Cayley diameter, $m=|G|$, and $\ell(t)=\log(e+t)$. Throughout, $G$ is a finite nonabelian simple group and $S$ is any generating set. The Lean declaration [`Vtlean.FiniteSimple.growth_and_diameter`](Vtlean/FiniteSimple/Diameter.lean) proves the two bounds in the 9 December draft by Sean Eberhard and Freddie Manners.

$$
\log |B_S(R)| \ \ge\ b\,\frac{(\log R)^2}{\ell(\log R)^4}
\qquad (R\in\mathbb R,\ 1\le R\le D),
$$

$$
\log D \ \le\ C\,\sqrt{\log m}\,\ell(\log m)^2.
$$

The constants come before the group, the generating set and the radius. The explicit choices $b=\exp(-9{,}000{,}000)$ and $C=b^{-1/2}=\exp(4{,}500{,}000)$ are convenient conservative values. All logarithms are natural. Lean requires `[Group G] [Finite G] [IsSimpleGroup G]`, a proof of `¬ IsMulCommutative G`, and `Subgroup.closure (S : Set G) = ⊤`. A caller can supply an arbitrary finite generating set, including a nonsymmetric set or one containing the identity. Neither an enumeration of $G$ nor decidable equality on $G$ is an input.

## How the proof works

1. **Identify the metric.** [Metric.lean](Vtlean/FiniteSimple/Metric.lean) uses the original generating set in Mathlib's `SimpleGraph.mulCayley`. Adjoining inverse generators and removing the identity leaves this graph unchanged. For $R\ge0$, the proof of `dist_iff` identifies $d(x,y)\le R$ with $x^{-1}y\in B_S(R)$. The padded ball is $(\{1\}\cup S\cup S^{-1})^{\lfloor R\rfloor}$. Hence `diam_le_iff` gives $D\le R$ exactly when $B_S(R)=G$. A shortest path has distinct vertices, giving $1\le D<m$ here.

2. **Use the common series.** Take $1<R\le D$ and suppose the growth estimate fails. The shared result [`Vtlean.NonVN.uniform_series`](Vtlean/NonVN/Growth.lean) gives a finite subnormal series from $1$ to $G$. Each factor is covered by the image of the ball of radius $R^{1/10}$ in the relevant subgroup, or has a cyclic generator represented by an element of that ball. This is the single-scale proposition proved via [word reduction](Vtlean/NonVN/ShortSeries.lean).

3. **Apply simplicity.** [Collapse.lean](Vtlean/FiniteSimple/Collapse.lean) inducts on the series. The penultimate subgroup is normal in $G$. If it is $G$, discard this repetition and apply the induction hypothesis. If it is $1$, the factor is $G/1$. The cyclic case would make $G$ commutative. In the covered case each coset is a singleton, so $B_S(R^{1/10})=G$. This step uses simplicity and noncommutativity alone. The [growth proof](Vtlean/FiniteSimple/Growth.lean) now gives the contradiction
   $$
   D\le R^{1/10}<R\le D.
   $$
   The strict middle inequality handles the upper endpoint $R=D$. At $R=1$ the claimed lower bound is zero and the ball contains the identity.

4. **Take the final radius.** By `card_at_diam` the ball at $D$ has size $m$. Since $\ell$ is increasing and $D<m$, [Diameter.lean](Vtlean/FiniteSimple/Diameter.lean) gives
   $$
   b(\log D)^2\le \log m\,\ell(\log D)^4
         \le \log m\,\ell(\log m)^4.
   $$
   Taking a square root yields the displayed diameter estimate. This proof requires no classification of finite simple groups. The only dichotomy about normal subgroups comes from `Subgroup.Normal.eq_bot_or_eq_top`.

## Further forms

The following declarations are in the namespace `Vtlean.FiniteSimple` and available through `import Vtlean`.

| Lean declarations | Conclusion |
| --- | --- |
| `growth`, `diameter`, `growth_and_diameter` | Each part separately or both together with uniform positive constants |
| `growth_explicit`, `growth_rpow` | Logarithmic or power lower bound with the stated numerical coefficient for all real $1\le R\le D$ |
| `growth_loglog`, `growth_nat` | Ordinary log-log denominator for all real or integer $3\le R\le D$ |
| `growth_and_diameter_words` | Both estimates for a subset of $G$ using products of lists of length at most $R$ |
| `diameter_squared`, `diameter_explicit`, `diameter_exp` | The estimate before taking a square root, then bounds on $\log D$ and $D$ |
| `maxDiameter_spec`, `exists_maxDiameter_finset` | The maximum over generating sets is attained and has a finite generating set as a witness |
| `diameter_max`, `diameter_max_exp` | The same bounds on $\log D$ and $D$ for the maximum over all generating sets |
| `diameter_subpolynomial_at`, `diameter_subpolynomial`, `diameter_max_subpolynomial` | An explicit order threshold and the uniform eventual estimate $D\le m^\varepsilon$ for every $\varepsilon>0$ |

[Forms.lean](Vtlean/FiniteSimple/Forms.lean) gives the literal unsmoothed estimate
$$
|B_S(n)|\ge n^{\,b\log n/(\log\log n)^4}\qquad(3\le n\le D).
$$
The change of denominator uses the stronger intermediate coefficient `growthConstant`. In [IntegerGrowth.lean](Vtlean/NonVN/IntegerGrowth.lean), the two comparisons are $\ell(\log n)\le32\log\log n$ for $n\ge3$ and $32^4 b\le\text{growthConstant}$. The slack in the second inequality pays for the first.

[Maximum.lean](Vtlean/FiniteSimple/Maximum.lean) defines `maxDiameter G` as the supremum of Cayley diameters over generating subsets. This set of diameters is finite and nonempty because $G$ itself generates $G$. The proof supplies an attaining set, then applies the pointwise bound there. The growth theorem for any chosen $S$ always uses its own diameter as the upper endpoint.

[Subpolynomial.lean](Vtlean/FiniteSimple/Subpolynomial.lean) uses $\ell(z)^2\le64 z^{1/4}$ for $z\ge1$. With $z=\log m$ the estimate $D\le m^\varepsilon$ follows whenever $z\ge\max\{1,(64C/\varepsilon)^4\}$. The same threshold works simultaneously for every choice of generators.

## Statement using words alone

The separate [WordDiameter.by_words](examples/WordDiameter.lean) example states the results without any graph terminology in the theorem type. It defines the word ball by products of lists and specifies the diameter as the least natural number of letters sufficient to represent every element of $G$. It also proves that for every ordered pair $x,y$ there is a word $w$ in $S\cup S^{-1}$ with $x\prod w=y$ and length at most $\exp(C\sqrt{\log m}\,\ell(\log m)^2)$.

## Verification

[AuditFiniteSimple.lean](scripts/AuditFiniteSimple.lean) checks the combined
statement with the ball definition expanded, the formulation using lists of
letters, both endpoint radii and the maximum diameter.
[TraceFiniteSimple.lean](scripts/TraceFiniteSimple.lean) checks which declarations
the proof uses. In particular, the finite simple group argument uses the common
subnormal series independently of the cyclic extension theorem.

[CheckA5.lean](scripts/CheckA5.lean) illustrates the endpoint cases.
In the alternating group $A_5$, choose elements of orders $2,3,5$. Their
subgroup has order divisible by $30$, and simplicity rules out index two.
This gives a generating set $S$ of size at most three. The padded alphabet
has at most seven letters, so $|B_S(2)|\le 49<60$. Hence $D\ge 3$, and the
ordinary log-log estimate applies at $R=3$. Taking $S=G$ instead gives $D=1$
and tests the case where the two endpoints coincide.

See the [build instructions](README.md#building-and-checking) to run these
checks and the separate word example.
