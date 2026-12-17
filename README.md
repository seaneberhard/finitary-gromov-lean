# Growth of finitely generated groups

**The strongest common exponent certified here is $\alpha=2$.**
The [Lean certificate](powergap/PowerGap/Main.lean) covers the full range
$0<\alpha\le2$ with the same absolute constant $c=10^{-34}$.

Let $A$ be any finite generating set of $G$. Let $B_A(R)$ be the set of elements
represented by words of length at most $\lfloor R\rfloor$ in $A\cup A^{-1}$. All
logarithms are natural.

$$
\log |B_A(R)|> c(\log R)^\alpha .
$$

| Groups | Real radii |
| --- | --- |
| Finitely generated groups that are not virtually nilpotent | $R\ge1$ |
| Nonabelian finite simple groups | $1\le R\le\operatorname{diam}(G,A)$ |

The finite simple group result includes the diameter itself. At
$\alpha=2$ it yields

$$
\log\operatorname{diam}(G,A)\le 10^{17}\sqrt{\log |G|}.
$$

The diameter is that of the undirected Cayley graph in Mathlib.

## The common short series

In **any** finitely generated group, a single radius $R\ge1$ satisfying
$\log |B_A(R)|\le c(\log R)^\alpha$ gives a finite subnormal series
from $1$ to $G$. Each successive pair $H\triangleleft K$ satisfies at
least one of the following conditions.

- $K/H$ is finite and every coset meets $B_A(R^{1/10})$.
- $K/H$ is cyclic and some generator has a lift in $K\cap B_A(R^{1/10})$.

The [proof](powergap/PowerGap/Upgrade.lean) uses a low-rank approximation
of translations on one ball. A least counterexample would yield a large
family of separated operators with a small cover of its long products.
The [one-scale packing estimate](powergap/PowerGap/Matrices.lean) suffices
for the exponent $\alpha=2$. The [induction](powergap/PowerGap/Iteration.lean)
shows how a stronger packing estimate would improve the exponent.

In the general case the proof ascends through the short series. In the
simple case its last strict step forces the short ball to cover the group.

The proof builds on Sean Eberhard and Freddie Manners’ short-series
method and [Anish Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean).
[Proof guide](powergap/README.md) · [Source credits](powergap/NOTES.md)

## Check the result

With Git and elan installed, run the following from the repository root.

```sh
cd powergap
bash scripts/check.sh
```

Add `--fresh` for a full kernel replay including dependencies.
[Verification](VERIFICATION.md) identifies tested revisions. The
[Lean proof guide](powergap/README.md) gives the pinned toolchain and sources.

```lean
import PowerGap.Main

open BGT.Gap.Power

#print Certificate
#check certified_two
#check certified_range
#check simple_diameter
#print axioms certified_two
#print axioms certified_range
```

The current certificate is in `powergap/`. The separate
[Vtlean development](RESEARCH.md) has its own toolchain and manifest.
Use `bash scripts/check-release.sh` at the repository root to check both.
