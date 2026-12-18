# Growth of finitely generated groups

**Current Lean-certified exponent**

$$
\alpha=2+\frac{7}{68}\approx 2.102941
$$

[Lean certificate](powergap/PowerGap/Main.lean) · [Proof (PDF)](paper/growth-gap.pdf) · [TeX](paper/growth-gap.tex) · [Verification](VERIFICATION.md)

Let $B_A(r)$ be the ball of radius $r$ for a finite generating set $A$ of $G$, using words in $A\cup A^{-1}$.
For an absolute constant $c>0$ and real radii $r\ge 1$ we have

$$
\log\frac{|B_A(R)|}{|B_A(r)|}>c\left(\log\frac{R}{r}\right)^\alpha
$$

- if $G$ is not virtually nilpotent and $2r\le R$, or
- if $G$ is a nonabelian finite simple group and $2r<R\le\mathrm{diam}(G,A)$.

Taking $r=1$ also gives the usual lower bound for $\log |B_A(R)|$.

[Proof guide and further results](powergap/README.md) · [Credits](powergap/NOTES.md#provenance)
