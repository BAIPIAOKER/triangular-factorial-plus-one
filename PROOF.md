# Proof outline

Write $T_k=k(k+1)/2$. We seek every solution of $n!+1=T_k$.
The two ranges below meet at 90,000. The cutoff belongs to the second range.

## 1. A certificate for the finite range

A solution gives $8n!+9=(2k+1)^2$. For each $n<90{,}000$ other than 2,
the [finite certificate](lean/Triangular/Finite90000.lean) supplies a prime
$p\equiv3\pmod 4$ and a nonzero residue $a$ with

$$
8n!+9\equiv-a^2\pmod p.
$$

A square cannot have that residue because $-1$ is a nonsquare modulo $p$.
For example, at $n=3$ the discriminant is $57$, which is $2$ modulo $11$.
The nonzero square residues modulo $11$ are $1,3,4,5,9$.

The actual certificate uses 14 primes larger than the cutoff. It carries
the running factorial residue modulo their product from one index to the
next. Lean checks the witnesses in 88 blocks, including the match between
the end of one block and the start of the next. At the remaining index,
$n=2$ gives $T_k=3$, hence $k=2$.

## 2. From a large solution to consecutive integers

Suppose $n\ge90{,}000$. Reducing $k(k+1)=2n!+2$ modulo 3 gives
$k\equiv1\pmod 3$. Substitution of $k=3u+1$ yields

$$
9u(u+1)=2n!,\qquad u>0.
$$

This is [the reduction](lean/Triangular/Bridge.lean). Put $M=u(u+1)$,
$X=\operatorname{lcm}(1,\ldots,n)$ and
$Y=X/\operatorname{lcm}(1,\ldots,\lfloor n/2\rfloor)$.
Each prime divisor of $M$ divides $X$. Every prime appearing in $M$
with multiplicity exactly one divides $Y$, since such a prime must exceed
$n/2$. The proof handles the exceptional factors 2 and 3 explicitly.

## 3. Opposite orientations

The [spectral inequality](lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean),
the local-to-global comparison and [Tariolle’s height estimate](lean/HeightBridge.lean)
give bounds for the ordered pairs $(u,u+1)$ and $(u+1,u)$.
[ShortOrientation.lean](lean/Triangular/ShortOrientation.lean) proves the
required hypothesis of the height estimate. Combining both directions
removes the dependence on which of the coprime neighbors contains a prime.

The resulting necessary inequality is

$$
0.464\log M \le
2\left(\max\left\{\frac{\log(u+1)}3,10\right\}+2.333\right)
+0.928\log X+0.536\log Y+1.392\log 3.
$$

## 4. The bounds conflict

The [Chebyshev argument](lean/Triangular/Cheb.lean) uses a periodic floor sum
with denominators 2, 3, 5 and 30. The [factorial estimates](lean/Triangular/ChebEnvelope.lean)
and [explicit bounds](lean/Triangular/ChebBounds.lean) give

$$
0.928\log X+0.536\log Y\le1.343n+1280.
$$

Meanwhile $9M=2n!$ implies $\log M\ge10.4n-2$, and
$2\log(u+1)\le\log M+\log2$. If the maximum in the preceding height bound
is $\log(u+1)/3$, the excess in the linear terms alone at the cutoff is
$((0.464-1/3)10.4-1.343)\cdot90{,}000=1434$.
It exceeds the additive errors, and the excess increases thereafter.
The branch in which the maximum is 10 gives a contradiction as well.
[ShortTail.lean](lean/Triangular/ShortTail.lean) proves these inequalities with
exact rational constants. [Infinite90000.lean](lean/Triangular/Infinite90000.lean)
combines the two incompatible estimates.

## Related work

- [Santi Spadaro, *A variant of Brocard’s Problem*](https://mathoverflow.net/questions/450771), the original question.
- [Florent Tariolle, *A Lean Proof of the Brocard–Ramanujan Conjecture*](https://arxiv.org/abs/2612.26449), especially the directed estimate in Lemma 3. The square problem and this triangular problem have different discriminants.
- [Florent Tariolle, generalizations to factorial quotients](https://arxiv.org/abs/2612.33466), for related weighted prime sum methods.
- [Adam Henriksson, *Finiteness in the generalized Brocard–Ramanujan problem*](https://github.com/ad-he-nx/brocard-ramanujan-lean). Splitting $k$ into its two parity classes turns $T_k-1$ into an integer polynomial and gives a route to the weaker finiteness question.
