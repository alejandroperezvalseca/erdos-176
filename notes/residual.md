# Subtracting the average of the end slots

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Cycle/Bound.lean) · [Integer checks](../pruebas/residual.py) · [Full proof guide](square.md)

**Theorem.** For every $k\ge542$ we have $N(k,2)\le k^2$. If $k\equiv3\pmod4$, the same conclusion holds from $488$. In particular the [known lower bound](../RESULTS.md#the-counterexample) gives

```math
N(2^m-1,2)=(2^m-1)^2\quad(m\ge9),\qquad N(511,2)=261\,121.
```

This proof reduces the [previous Lean threshold of 1006](twist.md). It uses the standard mathlib axioms. The [computer-assisted proof for all lengths](square.md) uses other estimates in the intermediate range.

A [sharper count at the ends](trim.md) lowers the formal thresholds to 482 and 428 respectively, using the same projection.

The key change is to project after subtracting a weighted average of both ends of a progression. The unknown energy of its sum cancels in the upper bound. In the lower bound a centered test can lose only its own slot. This leads to a comparison of seven small integer sums.

## 1. An upper bound with a cancellation

We need only consider odd $k$. Suppose there is a signing $f$ of the $k^2$ positions $[0,k^2)$ for which all $k$-term sums are signs. Write $p=k+1=2h$ and $q=k-1$. Use both orientations of every progression $(a,d)$ with $d\ne0$ and $0\le a,a+kd < k^2$. Put $X_i=f(a+id)$, $Z=\sum_{i=0}^k X_i$ and $Y_i=X_i+X_{k-i}$. Let $B$ be the sum of $Z^2$ for positive steps. Thus $`\|Z\|^2=2B`$ with our [directed inner product](../formal/Erdos176/Residual/Field.lean).

The [neighboring-slot estimates](stability.md#3-comparing-neighbouring-slots) give, for $0\le i,j < L$ and $2L\le k+1$,

```math
\begin{aligned}
\langle Z,Y_i\rangle &\ge 2B-8k^2i,\\
\langle Y_i,Y_j\rangle &\le 2k^2(q\,\mathbf{1}_{i=j}+4\min(i,j)).
\end{aligned}
```

Indeed the first inequality is [the drift bound](../formal/Erdos176/Stability/Drift.lean) counted twice. The second follows by [expanding the pair](../formal/Erdos176/Stability/Energy.lean) and adding the [near and far bounds](../formal/Erdos176/Stability/Norm.lean).

Take nonnegative integer weights $u_i$ supported on $0\le i < L$. Set

```math
\begin{aligned}
A&=\sum_i u_i,\quad P=\sum_i u_i^2,\quad Q=\sum_i i u_i,\quad
R=\sum_{i,j}u_i u_j\min(i,j),\\
S&=\sum_i u_iY_i,\qquad H=2AZ-S.
\end{aligned}
```

The square term $`4A^2\|Z\|^2=8A^2B`$ cancels with the contribution $-8A^2B$ from $-4A\langle Z,S\rangle$. Hence the [residual norm](../formal/Erdos176/Residual/Norm.lean) satisfies

```math
\|H\|^2\le2k^2(qP+4R+16AQ).
\qquad (1)
```

## 2. A centered test pays only for its own slot

Use the [centered tests](center.md#2-reading-a-progression-from-inside) $U_j$ on the strips $[pj,p(q-j))$. In each residue class modulo $p$ let $s=q-2j$ and let $F$ be the column sum in the strip. Write $W_j=\sum_b(s^2-F_b^2)$. The test at $x=a+jd$ has value $G=s f(x)-F$ if $x$ belongs to the strip and $d\in D_x^\ast$, and zero otherwise. Here $D_x^\ast$ consists of the nonzero steps with $0\le x+kd < k^2$. These are the $q$ steps on the support of the test at $x$.

For $0\le i\le k$, $i\ne j$, add back the zero step. The $k$ positions $x+(i-j)d$ form an allowed progression by the [row geometry](../formal/Erdos176/Center/Moving.lean). Their sum is a sign. After removing $f(x)$ the sum has nonpositive product with $G$, since $G f(x)\ge0$. At $i=j$ the sum without the zero step is $q f(x)$. Also $\sum_x G f(x)=W_j$ over the strip. This proves the [slot calculation](../formal/Erdos176/Residual/Cross.lean)

```math
\langle U_j,X_i\rangle\le0\quad(i\ne j),\qquad
\langle U_j,X_j\rangle=qW_j.
```

Let $0\le j < M$, with $2M\le k+1$. Then $i+j < k$ for every $i < L$. In particular $\langle U_j,S\rangle\le q u_j W_j$.

Put $z=\lfloor5k/16\rfloor-8$ and $w_j=3k+z-28j$. For $k\ge70$ and $288M+560\le31k$, the [slot comparison](../formal/Erdos176/Interior/Compare.lean) gives

```math
(8p+w_j+16j)^2\le128p(q-2j).
```

In fact $8+z\le5k/16$ gives $22k(8+z)+(8+z)^2+128\le7k^2$. The condition on $M$ gives $144M+256\le8k+24(8+z)$. The [centered estimate](center.md#3-a-lower-bound-in-one-column) now gives $8\langle U_j,Z\rangle\ge w_jW_j$. We conclude that

```math
4\langle U_j,H\rangle\ge(Aw_j-4q u_j)W_j.
```

## 3. Projection

Put $U=\sum_{j < M}U_j$. By [the same-orientation norm bound](../formal/Erdos176/Center/Project.lean), $`\|U\|^2\le q^2\sum_{j < M}W_j`$. Expand $`\|4kH-3AU\|^2\ge0`$, use (1) and the preceding correlation, then divide by $k$. This gives the [projection inequality](../formal/Erdos176/Residual/Projection.lean)

```math
\begin{aligned}
C_j(k)&=(9k+6z-168j)A-24q u_j,\\
A\sum_{j < M} C_j(k)W_j&\le32k^3(qP+4R+16AQ).
\end{aligned}
\qquad (2)
```

## 4. A single comparison at the threshold

Choose a threshold $K\ge70$ with $2L\le K+1$ and $288M+560\le31K$. Put

```math
c_j=(174K-16(54+168j))A-384K u_j.
```

For every $k\ge K$, the inequality $16z\ge5k-144$ gives $16K C_j(k)\ge k c_j$. Also $K(qP+4R+16AQ)\le k(KP+4R+16AQ)$. If each $c_j\ge0$ and $dK^3 W_j\ge k^3 v_j$ for some positive $d$, then (2) implies the [integer comparison](../formal/Erdos176/Residual/Scale.lean)

```math
A\sum_{j < M}c_jv_j\le512dK^3(KP+4R+16AQ).
\qquad (3)
```

For the three main cases use

```math
v_j=(K-4j-3)\left(r(K+1)^2-(a+bj)(K+1)-c\right).
```

The [interior rows](interior.md#3-three-variance-bounds) give the first row of the next table, before expanding the product. The [alternating sum](twist.md#4-from-the-diagonal-to-the-strips) gives the other two. Thus $dW_j$ is at least this product with $k$ in place of $K$. Dividing the first factor by $k$ and the second by $k^2$ gives two nondecreasing nonnegative functions from $K$ onwards for each retained $j$. For the second, use $a\ge2r$ and the expansion $r-(a+bj-2r)/k-(a+bj-r+c)/k^2$. This proves the required [scaling of the variance](../formal/Erdos176/Residual/Strip.lean).

| Case | $r$ | $a$ | $b$ | $c$ | $d$ |
|---|---:|---:|---:|---:|---:|
| Even $h$ | 1 | 98 | 16 | 0 | 8 |
| Odd $h$, small alternating sum | 1 | 108 | 18 | 9 | 9 |
| Odd $h$, large alternating sum | 3 | 320 | 80 | 0 | 20 |

The odd cases here assume $3\nmid p$. If instead an odd $d\ge3$ divides $p$, the [interlacing estimate](odd.md#1-variance-inside-each-strip) gives $dW_j\ge p((q-2j)^2-4d^2(j+1)^2)$. Take

```math
v_j=K\left((K-1-2j)^2-4d^2(j+1)^2\right).
```

The factor in parentheses is nonnegative for the indicated indices. After normalization by the square of the length it is nondecreasing. This gives the [divisor comparison](../formal/Erdos176/Residual/Divisor.lean).

## 5. Seven strict inequalities

Use $u_i=\max(0,L-i)$. For every row, $c_j\ge0$ for $j < M$. The final column is the left side minus the right side in (3). Every entry is strictly positive.

| Case | $K$ | $M$ | $L$ | Excess |
|---|---:|---:|---:|---:|
| Even $h$ | 488 | 25 | 10 | 199464891920624 |
| Small | 549 | 25 | 11 | 1054839256724880 |
| Large | 552 | 17 | 12 | 359718890791104 |
| $3\mid p$ | 182 | 12 | 6 | 752981270496 |
| $5\mid p$ | 248 | 16 | 7 | 795220213760 |
| $7\mid p$ | 320 | 20 | 8 | 15210253516800 |
| $11\mid p$ | 490 | 20 | 10 | 60071228756000 |

For $k\equiv3\pmod4$, use the first row. For $k\equiv1\pmod4$ and $k\ge552$, either $3\mid p$ or the alternating sum gives one of the next two rows. The only lengths congruent to one modulo four from 542 to 551 are 545 and 549. Their successors are divisible by 3 and 5 respectively. This [completes the cases](../formal/Erdos176/Residual/Cutoff.lean).

The [seven Lean proofs](../formal/Erdos176/Residual/Compare.lean) in the comparison and divisor modules use ordinary `decide` for the finite arithmetic. The [Python audit](../pruebas/residual.py) independently forms the overlap from squared tail sums, checks the local sign identities and computes the displayed differences.

~~~sh
python3 pruebas/residual.py
cd formal
lake build Erdos176.Cycle.Bound
~~~
