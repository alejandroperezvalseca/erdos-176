# Two distinguished columns and the even residues

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof at 201](../formal/Erdos176/Distinguished/Cutoff.lean) · [Lean proof at 193](../formal/Erdos176/Bias/Cutoff.lean) · [Arithmetic check](../pruebas/bias.py)

The [first-shift argument](coupling.md) leaves nine possible exceptions above 157. We remove 193 and 201, giving the square bound for **every $k\ge188$** with the standard mathlib axioms. The key is that two individual columns have small sums, and the even columns have a small sum in aggregate.

Use the [two interlaced diagonals](interlace.md). Write $p=k+1=2h$, where $h$ is odd and $3\nmid p$. We need $p\ge164$. In strip $j$ put $a=2j+2$, $s=p-a$, $R=p-2a$, $t=\max(3,j+1)$, with $4a\le p$. Let $W_j$ be the sum over columns of $s^2$ minus the square of the column sum. The set $I=\{d:w_d\ne w_{2d}\}$ selects one member of each opposite pair modulo $p$. We consider the two completed words of length $p$ separately when either has a large alternating sum.

## 1. Keeping the two costs separate

Suppose a completed word has alternating sum of magnitude $g\ge p/2$. Let $T$ count cyclic changes over all shifts, $e$ over the even shifts, and $z$ count even shifts outside $I$. Put $b=2t+4$ and $c=2j+10$. The [two charges](diagonal.md) for the main diagonal and the [shifted version](../formal/Erdos176/Distinguished/Heavy.lean) give

```math
\begin{aligned}
R(e+(2g-p)z)&\le W_j+bpR,\\
RT&\le R(e+pz)+2W_j+cpR.
\end{aligned}
```

Multiply the first inequality by $p$ and the second by $2g-p$. Use $4e=2T-g^2$ and $2T\ge p^2-4$. With $P=g^3-pg^2+p^2g-4g$ we get

```math
2(4g-p)W_j\ge R\big(P-2p(bp+c(2g-p))\big).
```

For $0\le j\le10$ the difference $D=2b-c$ lies in $[4,22]$. The [cubic estimate](../formal/Erdos176/Distinguished/Cubic.lean) yields

```math
20W_j\ge R(3p^2-20bp+(4D+10)p). \qquad (1)
```

To verify the estimate put $H=10P-3p^2(4g-p)$. The required difference is $H-10p(4g-p)+8pD(3g-2p)$. Two identities are useful.

```math
\begin{aligned}
16(H+40g)&=(10g+5p)(4g-3p)^2+(3p-2g)p^2,\\
25(H+40g)&=(10g+2p)(5g-3p)^2+(57p-80g)p^2 .
\end{aligned}
```

Use the first identity and $D\ge4$ for $3g\ge2p$, the second and $D\le22$ otherwise. Drop the square and use $p\ge164$ in the remaining term. In both cases $160g\le p^2$ absorbs the linear term in $g$.

## 2. A contribution known in advance

Suppose both alternating sums have magnitude at most $p/2$. Use the [two thresholds](truncation.md) with $M_d$ the number of discrepancies from $w$ in the pair of columns at $d,d+h$. Put

```math
F(m)=6\min(2m,p)+\min(6m,2p),\qquad C_j=5p^2-6pa-9a^2.
```

The shift $h$ belongs to $I$, and doubling fixes its opposite pair. Removing this shift from the two change counts costs at most $16p$ in total, since the two truncated expressions are each bounded by $8p$. The sum of the remaining pair charges still counts each remaining pair four times. Thus

```math
\sum_{d\in I,\ d\ne h}F(M_d)\ge p^2-8-9(2t+3)p-4p .
```

We now insert a direct estimate for the [removed pair](../formal/Erdos176/Distinguished/Pair.lean). Before trimming, column zero is obtained by deleting one sign from a $k$-term progression of step $p$. Its sum has magnitude at most two. The column at $h$ has sum of magnitude at most four by interlacing two progressions of step $h$. Removing $2j$ signs from each column increases these bounds to $a$ and $a+2$. Their total contribution to $W_j$ is at least $X=2s^2-a^2-(a+2)^2$. Applying the [pair inequality](truncation.md#2-paying-for-the-two-thresholds-together) to the other pairs proves

```math
27pW_j\ge U_j:=C_j(p^2-8-9(2t+3)p-4p)+27pX . \qquad (2)
```

## 3. Shortening one margin

At 193 the preceding inequality needs a further improvement. Since $w_d=-w_{2d}$ on $I$ and $2I$ covers the even residues once, we may write

```math
B=\left|\sum_{d\in I}w_d\right|=\left|\sum_{d\ {\rm even}}w_d\right|.
```

The [sum over the full even columns](../formal/Erdos176/Bias/Even.lean) has absolute value at most $p$. Trimming costs at most $2jh$. For $m_d$ errors in a single column it costs $2m_d$ to replace the signs by $w_d$. Since the even columns meet each opposite pair once, the [sector inequality](diagonal.md#1-charging-only-the-errors-in-the-strip) gives $4R\sum_{d\ {\rm even}}m_d\le W_j$. Consequently

```math
2RsB\le W_j+Rpa. \qquad (3)
```

The first role in a crossing needs margin $t$, the second only $j$. For a grid of length $L\in\{k,k-1\}$ write $E_u(i)=\mathbf1_{i < u}+\mathbf1_{i\ge L-u}$ for $0\le i < k$. The two roles at $i$ have respective costs $E_t(i)(1+G_i w_d)$ and $E_j(i)(1-G_i w_d)$, with the translated reference word on the second grid. Summing over $I$ costs at most

```math
h(E_t(i)+E_j(i))+B(E_t(i)-E_j(i)).
```

Here $E_t\ge E_j$ and $\sum_i E_u(i)=2u+k-L$. Summing over $i$ and including the [remaining charges on both grids](../formal/Erdos176/Bias/Loss.lean) gives $\sum_{d\in I}l_d\le4p(t+j+3)+8(t-j)B$. In (2) we may therefore add $9C_j(t-j)(p-2B)$ to the right side. Eliminating $B$ with (3) gives the [improved bound](../formal/Erdos176/Bias/Height.lean)

```math
W_j\ge\left\lfloor
\frac{RsU_j+9C_j(t-j)pR^2}{27pRs+9C_j(t-j)}
\right\rfloor . \qquad (4)
```

## 4. The four comparisons

Use the [first-shift comparison](coupling.md#4-integer-checks) with the following parameters. The last row uses [individual integer weights](../formal/Erdos176/Bias/Weights.lean) with scale $800$.

| $k$ | Bound | $M$ | Ramp multiplier or weights $v_1,\ldots,v_{M-1}$ | $C$ |
|---:|---|---:|---|---:|
| 201 | (1) | 11 | 33 | 3000 |
| 201 | (2) | 9 | 36 | 2900 |
| 193 | (1) | 11 | 32 | 2900 |
| 193 | (4) | 9 | $266,241,215,189,161,128,78,0$ | 2810 |

The kernel checks all four strict inequalities. The [arithmetic check](../pruebas/bias.py) also solves the two affine inequalities for $B$ at their crossing and checks (1) at every integer value of $g$ in range. The lengths $189,191,195,197,199$ follow from divisors $5,3,7,3,5$ of $k+1$, respectively. The [reduction](../formal/Erdos176/Bias/Reduction.lean) leaves only $163,165,171,175,177,183,187$ above 157. A [comparison across adjacent strips](layers.md) handles all seven.

~~~sh
python3 pruebas/bias.py
cd formal
lake build Erdos176.Bias.Reduction
~~~
