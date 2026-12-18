# Growth of finitely generated groups

**Largest exponent certified in this revision**

$$
\alpha_{\ast}=1+\frac{\log 10001}{\log 10000}=2.0000108568\ldots
$$

[Lean certificate](powergap/PowerGap/Main.lean) · [Natural-language proof (PDF)](paper/growth-gap.pdf) · [TeX source](paper/growth-gap.tex) · [Verification](VERIFICATION.md)

One absolute constant $c>0$ works for **every** $0<\alpha\le\alpha_{\ast}$.
Lean proves the strict inequality $\alpha_{\ast}>2$ in
[Gain.lean](powergap/PowerGap/Gain.lean). The exact expression above defines
the endpoint. The decimal is for orientation.

## Growth

Let $A$ be any finite generating set of $G$. Write $B_A(R)$ for the set of
elements represented by words of length at most $\lfloor R\rfloor$ in
$A\cup A^{-1}$. All logarithms are natural. For the groups and real radii
below, the certificate gives

$$
\log |B_A(R)|>c(\log R)^\alpha .
$$

| Groups | Real radii |
| --- | --- |
| Finitely generated groups that are not virtually nilpotent | $R\ge1$ |
| Nonabelian finite simple groups | $1\le R\le\mathrm{diam}(G,A)$ |

The finite simple group result includes the undirected Cayley diameter.
Evaluating the bound there gives

$$
\log\mathrm{diam}(G,A)\le \left(\frac{\log |G|}{c}\right)^{1/\alpha_{\ast}}.
$$

## The common short series

In **any** finitely generated group, a single radius $R\ge1$ satisfying
$\log |B_A(R)|\le c(\log R)^\alpha$ gives a finite subnormal series
from $1$ to $G$. Each successive pair $H\triangleleft K$ satisfies at
least one of the following conditions.

- $K/H$ is finite and every coset meets $B_A(R^{1/10})$.
- $K/H$ is cyclic and some generator has a lift in $K\cap B_A(R^{1/10})$.

The [proof](paper/growth-gap.pdf) compresses translations on one ball.
A least counterexample would yield many separated rotations whose
long products admit a small cover. The
[rotation estimate](powergap/PowerGap/RotationTheorem.lean) rules this out.
Its saving in the dimension is what raises the growth exponent above two.

The proof builds on Sean Eberhard and Freddie Manners’ short-series
method and [Anish Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean).
[Proof guide](powergap/README.md) · [Source credits](powergap/NOTES.md#provenance)

## Check this milestone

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
#print gain
#check gain_gt
#check certified_gain_range
#check certified_gain
#check gain_diameter
#print axioms certified_gain_range
#print axioms gain_diameter
```

The [separate Vtlean development](RESEARCH.md) uses its own toolchain.
Run `bash scripts/check-release.sh --fresh` at the root to check both
projects and replay PowerGap. The [verification record](VERIFICATION.md)
explains how to identify and reproduce this milestone.
