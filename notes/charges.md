# Summing the endpoints by residue class

Alejandro Perez-Valseca · 21 December 2026 · [Theorem in Lean](../formal/Erdos176/Charges/Bound.lean) · [Integer calculation](../pruebas/charges.py) · [Independent checks](../pruebas/charges_audit.py) · [Proof guide](universal.md)

**Theorem.** For every $k\ge152$ we have $N(k,2)\le k^2$. The conclusion also holds if any of the following conditions holds.

| Divisor of $k+1$ | Minimum $k$ |
|---:|---:|
| 3 | 95 |
| 5 | 129 |
| 7 | 153 |

The proof of these statements uses only `propext`, `Classical.choice` and `Quot.sound`. Together with [the earlier bound from 158](layers.md), it replaces thirteen matrix calculations in the [universal proof](../formal/Erdos176/Goss/Universal.lean). The finite matrix part now consists of 63 odd lengths. Only six of these exceed 127.

Two changes account for the improvement. The endpoints of a progression are congruent modulo $k$, so we can sum the cross terms of the two endpoints exactly. At length 157 we also keep the functions of the error counts from the two diagonal estimates, down to the last comparison with the column polynomials.

## 1. Pairing the endpoints

We use [the notation for nested strips](layers.md#1-moving-the-reading-along-a-progression) and assume that the signs avoid discrepancy two on every $k$-term progression. Write $p=k+1=2h$, $q=k-1$. On the square $0\le x < k^2$ put

```math
y_x=\begin{cases}
qf(x)-F_0(x\bmod p)&0\le x < pq,\\
0&x=pq,
\end{cases}
\qquad L_t=\sum_{c=0}^{k-1}y_{ck+t}\quad(0\le t < k).
```

Every ordered pair of distinct sites in a residue class modulo $k$ gives the endpoints of exactly one directed progression of length $p$. Conversely all such directed progressions arise in this way. For the vector $U_0$ read at the first site, and reversal $\rho$, we obtain

```math
\langle U_0,\rho U_0\rangle
=\sum_{t=0}^{k-1}L_t^2-\sum_x y_x^2
=\sum_{t=0}^{k-1}L_t^2-qW_0 .
```

To bound $L_t$ first keep the unmodified contrast at $pq$. The $k$ signs at step $k$ sum to a sign. Their residues modulo $p$ are $t-c$ for $0\le c < k$, so just one residue is missing. By the [coset estimate](../formal/Erdos176/Smooth/Cosets.lean) the full sum of the $F_0$ has magnitude at most $2p$. The missing column costs at most $q$. Thus the unmodified sum has magnitude at most $q+2p+q=4k$. Setting the last contrast to zero costs at most $2q$, giving $|L_t|\le6k$.

As $`\|U_0\|^2=q^2W_0`$, the [endpoint calculation](../formal/Erdos176/Charges/Ends.lean) proves

```math
\|U_0+\rho U_0\|^2\le2q(q-1)W_0+2k(6k)^2 . \qquad (1)
```

The previous bound was $2q(q+3)W_0$. This term occurs with coefficient nine in the squared norm used for the projection. In [the affine comparison](layers.md#3-a-polynomial-for-each-column) change the intercept and slope by

```math
U\ \longleftarrow\ U+18Fk(6k)^2,\qquad
Z_*\ \longleftarrow\ Z_*-72Fq . \qquad (2)
```

Here $F=B^2kCA^2$. The [projection with (1)](../formal/Erdos176/Charges/Project.lean) gives exactly the same polynomial test with (2) and the weights listed below.

## 2. Which functions of the errors to use

At depth $j$ write $\alpha=2j+2$, $s=p-\alpha$, $R=p-2\alpha$, $t=\max(3,j+1)$. The approximating signs $w$ satisfy $w_{d+h}=-w_d$. Take $`I=\{d:w_d\ne w_{2d}\}`$, one shift in each opposite pair. For $d\in I$ let $x,y$ be the two error counts in the strip and $m=x+y$. We use $0\le x,y\le h$ and $|x-y|\le\alpha$. The contribution of the pair to $W_j$ is

```math
H(m)-2(x-y)^2,\qquad H(m)=2m(2s-m).
```

The pair represented by $h$ has its own [lower bound for the column polynomials](layers.md#4-the-ordinary-pairs-and-the-exceptional-pair). Its contribution to $W_j$ is at most $2s^2$. It follows that

```math
W_j\le 2s^2+\sum_{d\in I,\ d\ne h}H(m_d). \qquad (3)
```

We need a function $J_j$ and integer $Y_j$ such that the sum of $J_j(m_d)$ over $I$ with $h$ removed is at least $Y_j$. We may then use $J_j$ in place of $H_j$ in [the minimum over nested strips](layers.md#5-the-minimum-along-a-chain-of-strips). The [recursion](../formal/Erdos176/Charges/Chain.lean) only needs the total charge at each depth and the fact that going one strip deeper deletes at most four errors per pair.

**An odd divisor $r>1$ of $p$.** Use [the odd-divisor estimate](odd.md) and (3). The [charge and its lower bound](../formal/Erdos176/Charges/Light.lean) are

```math
J_j(m)=H(m),\qquad
Y_j=\left\lfloor p(s^2-r^2\alpha^2)/r\right\rfloor-2s^2 .
```

This deals with twelve lengths. At $k=157$, the period is 158 and its smallest odd divisor is 79. Here we use the [two interlaced diagonals](interlace.md). There are two cases, each common to all depths.

## 3. Two cases at 157

**Both alternating sums have magnitude at most $p/2$.** Write

```math
D=\left|\sum_{d\in I}w_d\right|,\qquad
L(m)=6\min(2m,p)+\min(6m,2p).
```

Retain the two truncations in [the estimate using the even residues](bias.md#3-shortening-one-margin). Before passing to a bound for the variance, the [inequalities](../formal/Erdos176/Bias/Height.lean) give

```math
\begin{aligned}
\sum_{d\in I,\ d\ne h}L(m_d)&\ge
p^2-8-9(t+j+3)p-4p-18(t-j)D,\\
2RsD&\le W_j+Rp\alpha .
\end{aligned}
```

Multiply the first line by $Rs$, insert the second and apply (3). This yields [the light case](../formal/Erdos176/Charges/Light.lean)

```math
\begin{aligned}
J_j(m)&=RsL(m)+9(t-j)H(m),\\
Y_j&=Rs\big(p^2-8-9(t+j+3)p-4p\big)\\
&\qquad-9(t-j)(Rp\alpha+2s^2).
\end{aligned}
```

**One alternating sum has magnitude $g\ge p/2$.** We can work with either completed word. Put

```math
J_j(m)=2(m+\min(m,\alpha,p-m)),\qquad
P=\sum_{d\in I}J_j(m_d).
```

This sum includes the distinguished pair. Since $|x-y|\le\min(m,\alpha,p-m)$, the charge dominates $4\max(x,y)$. Hence any set containing at most one shift from each opposite pair has total single-column error at most $P/4$. The same is true after adding $h$ to the set. This is [the estimate for either representative](../formal/Erdos176/Charges/Sector.lean).

Let $T$ count cyclic changes over all shifts, $e$ over the even shifts, and $z$ count even shifts outside $I$. Put $b=2t+4$ and $c=2j+10$. Use the same sets of shifts as in [the two diagonal inequalities](bias.md#1-keeping-the-two-costs-separate). The total multiplicities of these sets are four in the first estimate and eight in the second. Applying the preceding $P/4$ bound to each set gives, for [either completed word](../formal/Erdos176/Charges/Diagonals.lean),

```math
e+(2g-p)z\le P+bp,\qquad T\le e+pz+2P+cp .
```

Eliminate $z$ and use $4e=2T-g^2$, $2T\ge p^2-4$. We obtain

```math
2(4g-p)P\ge g^3-pg^2+p^2g-4g-2p(bp+c(2g-p)).
```

For the 880 pairs $0\le j\le10$, $79\le g\le158$, [integer comparison](../formal/Erdos176/Charges/Cubic.lean) shows that the right side is at least $2(4g-p)$ times the floor below. This finite check allows $p=158$. Removing the distinguished pair costs at most $2p$. We can therefore take

```math
Y_j=\left\lfloor\frac{3p^2-20bp+(4(2b-c)+10)p}{20}\right\rfloor-2p.
```

The [case split](../formal/Erdos176/Charges/Branches.lean) uses the second estimate at equality.

## 4. Weights and reproduction

Use $B=1000$, $D=1$ in the projection. The averaging vector begins at index zero. The strip coefficients $v_j$ and multiplier numerators $w_j^*$ begin at one. Unlisted entries are zero.

The [usual choice here](../formal/Erdos176/Charges/Settings.lean) has $A=10001$, $C=20855$ and $v=(382,347,305,262,190,165,141,118,95,71)$. Its averaging vector is

~~~text
1053 942 844 755 676 606 543 486 436 390 350 314 282 253 227 204
 184 166 150 136 123 112 102  94  87  81  75  71  68  65  63  63
~~~

For [95 and 101](../formal/Erdos176/Charges/Shorter.lean) take $A=10000$, $C=12636$, $v=(338,272,227,184,145,106,64,14,0,0)$ and

~~~text
1680 1399 1164 969 807 672 559 466 388 323 269 224 186 155 129 107
  89   74   62  52  43  36  30  25  20  17  14  12  10   8   6   5
~~~

With $a=k-3$ and the new $U$ in (2), put $\lambda_j=\lfloor akU w_j^*/(10^6 p^2 d_j)\rfloor$.

| Lengths | Case | $d_j$ | $w_j^*$ |
|---|---|---|---|
| 95, 101 | 3 | $p$ | 166449, 1608236, 2659963, 570340 |
| 107, 113, 119, 125, 131, 137, 143 | 3 | $p$ | 0, 2107000, 3149000, 238000 |
| 129, 139 | 5 | $p$ | 387000, 3534000, 2769000, 2996000 |
| 153 | 7 | $p$ | 727000, 4146000, 3952000, 3684000, 1491000 |
| 157 | Light | $Rs$ | 180708, 1056648, 705478, 477324, 93213 |
| 157 | Large alternating sum | 1 | 1237663, 4416122, 3644461, 2872753, 2153796, 1750376, 1289438 |

The minimum over error paths is zero in all 14 comparisons. Each satisfies [the strict inequality (7)](layers.md#5-the-minimum-along-a-chain-of-strips). The smaller difference at 157, in the light case, is $`5\,528\,133\,149\,892\,880\,966\,917\,381\,265\,263\,528`$. See [the two tests at 157](../formal/Erdos176/Charges/OneFiftySeven.lean) and [the other divisor tests](../formal/Erdos176/Charges/Divisors.lean).

The [second calculation](../pruebas/charges_audit.py) evaluates the column inequality before collecting coefficients. It checks all 219,380 ordered error pairs and computes the minima in the reverse direction. It also checks 182,820 omission bounds, the 880 cubic comparisons, and the endpoint identity on one test array for each of the 13 lengths.

~~~sh
python3 pruebas/charges.py
python3 pruebas/charges_audit.py
cd formal
LEAN_NUM_THREADS=1 lake build Erdos176.Charges.Bound
~~~

The [earlier divisor theorem](../formal/Erdos176/Cycle/Bound.lean) handles 149 and 155. Combining these results with the even lengths and the bound from 158 gives [`goss_from_152`, `goss_by_divisibility` and `goss_outside_six`](../formal/Erdos176/Charges/Bound.lean). For the universal theorem the [remaining matrix checks](../formal/Erdos176/Goss/FiniteSquare.lean) above 127 are at 133, 135, 141, 145, 147 and 151.
