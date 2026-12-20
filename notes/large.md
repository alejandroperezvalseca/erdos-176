# Goss's conjecture for all sufficiently large lengths

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Cycle/Bound.lean) · [Finite checks](../pruebas/large.py)

The [combined count](mixed.md) lowers the threshold to 57,284. The simpler argument below gives the original version.

**Theorem.** For every integer $`k\ge1\,000\,000`$,

```math
\boxed{N(k,2)\le k^2.}
```

The [conjecture of M. J. Goss, Jr.](https://zenodo.org/records/21430486) asks for this bound from $k=2$ onwards. The [even case](goss.md#even-lengths) holds for every length. This proof applies to every sufficiently large odd length, including those with $k+1$ a power of two. In particular the [periodic lower bound](../RESULTS.md#the-counterexample) gives

```math
\boxed{N(2^m-1,2)=(2^m-1)^2\quad\text{for all }m\ge20.}
```

The idea is to examine a single column that must be balanced. Each opposite pair in this column forces an initial run of equal signs on another progression, except where the word differs from a periodic approximation. A count on a cycle shows there are too few possible runs.

## 1. Opposite halves

Let $k$ be odd, $p=k+1=2h$ and $q=k-1$. Suppose the signs $f(0),\ldots,f(pq)$ avoid discrepancy two on every $k$-term progression. The length is $pq+1=k^2$. For $0\le b<p$ put

```math
T_b=\sum_{i=0}^{q-1}f(pi+b).
```

The [stability estimate](stability.md#1-stability-on-the-first-square) gives

```math
\sum_{b=0}^{p-1}(q^2-T_b^2)\le 2B,\qquad
B\le\tfrac{14}3 k^2\sqrt k. \qquad (1)
```

Indeed the left side is four times the number of opposite pairs within those columns. For $b<h$ the two columns $b$ and $b+h$ interlace to give $2q$ terms of step $h$. Each half of length $q$ extends to $k$ terms within this progression, so $|T_b+T_{b+h}|\le4$.

Choose $w$ on the residues modulo $p$ with $w_{b+h}=-w_b$ by taking $w_b$ to have the sign of $T_b-T_{b+h}$, breaking ties arbitrarily. In these two columns the number of positions with $f(x)\ne w_{x\bmod p}$ is

```math
D_b=q-\tfrac12|T_b-T_{b+h}|.
```

As $|T_b-T_{b+h}|\le2q$,

```math
2q^2-T_b^2-T_{b+h}^2\ge 2q D_b-8.
```

Thus the number $D$ of errors in the first $pq$ positions satisfies

```math
D\le B/q+2p/q\le 5k\sqrt k. \qquad (2)
```

The last inequality already holds for $k\ge100$.

## 2. Orienting an opposite pair

Write $g_i=f(pi)$ for $0\le i\le q$. These $k$ signs have sum $\pm1$ by the progression of step $p$. They give $(k^2-1)/4=p^2/4-p/2$ unordered opposite pairs.

For any such pair, read the progression from $pj$ to $pi$ with signed step $d=i-j$. Negative steps are allowed here by reversal. There are $k$ interior terms. Their sum is a sign, independent of orientation, and agrees with exactly one endpoint. Order the pair so this endpoint is $pi$. Set

```math
x_t=f(pj+td),\qquad \sigma=g_i,\qquad
\sum_{t=1}^{k} x_t=\sigma=x_p.
```

Discard orientations with $i<3$ or $i>q-3$. At most six possible endpoint indices are discarded, each incident to at most $p/2$ opposite pairs. At least $p^2/4-7p/2$ oriented pairs remain.

The terms $x_t$ now fit up to $t=p+3$, because $3\le i\le q-3$ and $|d|\le q<p$. All terms with $1\le t\le p+3$ lie in the first $pq$ positions. Call a remaining pair clean when none of the seven positions

```math
pj+td\quad(1\le t\le4),\qquad pi+td\quad(1\le t\le3)
```

is an error in (2). For a clean pair $x_t=x_{p+t}=w_{td}$ for $1\le t\le3$, with all subscripts of $w$ read modulo $p$.

The $p$ terms $x_1,\ldots,x_p$ sum to $2\sigma$. Shifting the window three times leaves that sum unchanged. In a $p$-term window of sum $2\sigma$ both endpoints must equal $\sigma$, since deleting either gives a $k$-term sum of absolute value one. It follows that $x_1=x_2=x_3=x_4=\sigma$. In particular,

```math
w_d=w_{2d}=w_{4d}=g_i. \qquad (3)
```

## 3. Counting the errors

For fixed $t$ and position $x$, there are at most $t$ pairs with

```math
x=pj+td=(p-t)j+ti.
```

Indeed, varying $i$ in $[3,q-3]$ changes the possible $j$ across an interval of length at most $t(q-6)/(p-t)<t$, since $1\le t\le4$. There are at most $t$ integers in this interval, and each $j$ fixes $i$. Likewise $x=pi+td=(p+t)i-tj$ allows $i$ to range across an interval of length at most $tq/(p+t)<t$, and each $i$ fixes $j$.

The number of unclean pairs is consequently at most $(1+2+3+4+1+2+3)D=16D$.

## 4. Counting the clean pairs on a cycle

Extend the $k$ signs $g_i$ by one arbitrary sign to a cyclic word $G$ of length $p$. For residues $d$ modulo $p$ put

```math
\Delta(d)=\#\{i:G_i\ne G_{i-d}\},\qquad
A=\{d:w_d=w_{2d}\},\qquad
C=\{d\in A:2d\in A\}.
```

Exactly one of $d,d+h$ belongs to $A$, since their doubles coincide and their signs are opposite. Thus $|A|=p/2$ and doubling is injective on $A$. In particular $C,2C\subseteq A$ have the same size.

For fixed $d$ the two orientations of a sign change occur equally often around the cycle. This follows by summing $G_i-G_{i-d}$ over $i$. Condition (3) fixes $G_i=w_d$ and requires $d\in C$. Hence the number of clean pairs is at most $L/2$, where $L=\sum_{d\in C}\Delta(d)$. There is no multiplicity here. The residues of $i$ and $d$ determine the original indices $i,j$ since both lie in $[0,p-2]$.

Among $G_i,G_{i-d},G_{i-2d}$ at most two of the three pairs are opposite. Summing over $i$ gives

```math
2\Delta(d)+\Delta(2d)\le 2p.
```

Sum this over $C$. The sum of $\Delta$ over $2C$ is at least $L-p(|A|-|C|)$, since $C\setminus 2C\subseteq A\setminus 2C$. Therefore

```math
3L\le p(|C|+|A|)\le p^2.
```

At most $p^2/6$ pairs are clean.

## 5. Conclusion

Combining the two counts with (2) forces

```math
\frac{p^2}{4}-\frac{7p}{2}\le\frac{p^2}{6}+16D
\le\frac{p^2}{6}+80p\sqrt p.
```

Thus $p\le960\sqrt p+42$, impossible for $\sqrt p\ge1000$. This proves the theorem.

## 6. Formal verification

The [original Lean theorem](../formal/Erdos176/Cycle/Count.lean) **no_large** uses only propext, Classical.choice and Quot.sound. In the formal argument we use $200D\le k^2$ for $`k\ge1\,000\,000`$ and allow up to $6k$ discarded orientations. The result still follows from the same count.

The components are the [approximation bound](../formal/Erdos176/Cycle/Distance.lean), [forced run](../formal/Erdos176/Cycle/Run.lean), [multiplicity bound](../formal/Erdos176/Cycle/Errors.lean), [cyclic count](../formal/Erdos176/Cycle/Hits.lean), [orientation of opposite pairs](../formal/Erdos176/Cycle/Cover.lean) and [final contradiction](../formal/Erdos176/Cycle/Count.lean).
