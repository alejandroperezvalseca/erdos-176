# Putting the two diagonals in the same strip

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Interlace/Odd.lean) · [Independent arithmetic](../pruebas/interlace.py) · [Proof guide](square.md)

**Theorem.** For $k\equiv1\pmod4$ with $k\ge242$, we have $N(k,2)\le k^2$.

This proof combines the [two interlaced diagonals](twin.md) with the [finite projection](projection.md). The reference signs are fixed before the strip is chosen. We can therefore use the same alternating sums on every strip. We also obtain a bound for even half-periods that is used in the [four-shift calculation](quartets.md).

## 1. Two cyclic words

Suppose that an avoiding signing exists for an odd length $k$. Thus every progression of $k$ terms in $[0,k^2)$ sums to a sign. Let $p=k+1=2h$, $q=k-1$ and fix a strip $A_j=[pj,p(q-j))$ with $8(j+1)\le p$. Its height is $s=p-a$ where $a=2j+2$.

Take the reference word $w$ from the [paired columns](trim.md). At each $d\bmod p$ let $m_d$ be the number of discrepancies in the strip and put $M_d=m_d+m_{d+h}$. We have

```math
w_{d+h}=-w_d,\qquad
0\le 2m_d\le p,\qquad |m_d-m_{d+h}|\le a .
```

Read $G_i=f(pi)$ for $0\le i < k$, and $G'_i=f(h+pi)$ for $0\le i < q$. Append any one sign to $G$. For the second word append two equal signs opposite to its sum, choosing either sign at a tie. The $q$ signs of the second word have sum of magnitude at most four. Indeed interlacing them with the $k$ signs of the first gives two $k$-term progressions of step $h$ sharing one sign, and the sum of the first word before extension has magnitude one. Both [completed words](../formal/Erdos176/Interlace/Words.lean) have sum of magnitude at most two.

For any cyclic word $F$ let $\Delta_F(d)$ count the indices $i$ with $F_i\ne F_{i-d}$. Put $D(d)=\Delta_G(d)+\Delta_{G'}(d)$. The total over all shifts is at least $p^2-4$.

## 2. A joint charge for the first observation

Let $I=\{d:w_d\ne w_{2d}\}$. This set contains exactly one residue from each pair $d,d+h$. Use $t=\max(3,j+1)$. For every $d\in I$ there are nonnegative integers $l_d$ such that

```math
\begin{aligned}
2D(d)&\le4(M_d+M_{2d})+l_d,\\
\sum_{d\in I}l_d&\le4bp,\qquad
b=\begin{cases}
2t+3& h\text{ odd},\\
t+j+3& h\text{ even}.
\end{cases}
\end{aligned}
\qquad (1)
```

Here are the details of the [two charges](../formal/Erdos176/Interlace/Charges.lean). Use origins $o=0,h$ with respective square sizes $L=k,q$. Write $F$ for the associated completed word and $u_d=w_{d+o}$. For a fixed $d$ take pairs $i-v=d\bmod p$ with $F_i=u_d$ and $F_v=-u_d$. Their number is $\Delta_F(d)/2$. The index $k$ can occur in just one role and costs at most one pair. Among the remaining indices require

```math
t\le i < L-t,\qquad r\le v < L-r,
```

where $r=t$ for odd $h$ and $r=j$ for even $h$.

For positions $z_\nu=f(o+pv+\nu(i-v))$, the [second window](grid.md#1-the-second-window) from $z_2$ through $z_p$ must sum to $F_i$ except at the wrong ordered pairs counted below. Since $u_d\ne u_{2d}$, [shifting that window](../formal/Erdos176/Interlace/Read.lean) forces a discrepancy at $z_{p+1}$ or $z_2$. Both sites are [in the strip](../formal/Erdos176/Interlace/Band.lean). The injection for each site is unchanged by translation. A translated column can lack its first site and gain a site outside the rectangle. The [mask](../formal/Erdos176/Interlace/Translate.lean) makes that last site agree with its prediction. The two grids thus charge at most $M_d+M_{2d}$ discrepancies.

Write $H_{iv}=f(o+ki+v)$. The turn $(F_i-F_v)(H_{vi}-H_{iv})$ is nonnegative. At a wrong ordered pair it equals four. In this case [at most one order can be wrong](../formal/Erdos176/Interlace/Direction.lean), because both window sums equal the same interior sign and the two targets are opposite. The sum of turns is at most $4k$ on the first grid and $8q$ on the second. For the latter, each line has length $q$ and [extends by one sign](../formal/Erdos176/Interlace/Lines.lean), so each sum has magnitude at most two. The [total number of wrong ordered pairs](../formal/Erdos176/Interlace/Tolls.lean) is therefore at most $k/2+q$.

On each grid a discarded index can play only one role at a given shift. Including the omitted index $k$, the cost for equal margins is at most $2t+p-L$ pairs per shift. For even $h$ the prescribed signs $u_d$ are [balanced over $I$](../formal/Erdos176/Interlace/Balance.lean). Indeed $2I$ comprises all even residues once, translation by $h$ pairs their signs, and $w_d=-w_{2d}$ on $I$. Thus each index excluded from just one role costs half as many pairs on average. This gives $t+j+p-L$ per shift on average. Summing both grids and the wrong windows over all shifts, then multiplying by four, yields [the allowances in (1)](../formal/Erdos176/Interlace/Limiting.lean).

## 3. Odd half-period, two small alternating sums

Assume $h$ odd. Write $g_F=|\sum_i(-1)^i F_i|$. If $2g_F\le p$ for each word, the [cyclic estimate](../formal/Erdos176/Interior/Light.lean) gives

```math
9\sum_{d\in I}\min(2\Delta_F(d),p)\ge 2p^2-18
```

for each one. The two summands for a given $d$ total at most $2\min(D(d),p)$. By (1) this is at most $2U_d+2U_{2d}+l_d$ with $U_d=\min(2M_d,p)$. Since doubling is bijective modulo $h$, summing yields $9\sum_{d\in I} U_d\ge p^2-9-9bp$.

The variance contributed by a pair of columns is

```math
V_d=2M_d(2s-M_d)-2(m_d-m_{d+h})^2 .
```

With $\gamma=2s-p/2-2a^2/p$, we have $V_d\ge\gamma U_d$. For $M_d\le a$ use $|m_d-m_{d+h}|\le M_d$. From $a$ to $p/2$ use $|m_d-m_{d+h}|\le a$ and the concavity of the resulting quadratic after subtracting $\gamma U_d$. On $[p/2,p]$ the truncation is constant and the same quadratic attains its minimum at $p/2$ because $4a\le p$. The [paired estimate](../formal/Erdos176/Interlace/Paired.lean) gives the [first lower bound](../formal/Erdos176/Interlace/Light.lean)

```math
W_j\ge\gamma(p^2/9-1-bp). \qquad (2)
```

## 4. A large alternating sum

Take $3\nmid p$. If $2g_G\ge p$, the [masked second test](diagonal.md) already excludes the lengths needed here. If $2g_{G'}\ge p$ use the same elimination on the translated grid. The first charge costs $(2t+4)p$ in the sum of changes on this grid. For the second charge take both margins equal to $j+3$, giving $(2j+10)p\le2(2t+4)p$. The [four roles](../formal/Erdos176/Interlace/ReadAll.lean) now charge the images under $d\mapsto cd+h$ for $c=1,2,3,4$. These maps are [still injective modulo $h$](../formal/Erdos176/Interlace/Shifted.lean). This gives the [second lower bound](../formal/Erdos176/Interlace/Tilt.lean)

```math
20W_j\ge(p-2a)(3p^2-20(2t+4)p). \qquad (3)
```

## 5. Projection

Use $M=11$, multiplier $33$ and $C=2950$ in [the finite comparison](projection.md#4-integer-comparison). For the eleven lengths $249+4i$ with $0\le i < 11$, both lower bounds give strictly positive excess. The smallest excess in each row occurs at $249$.

| Bound | Denominator | Minimum excess |
|---|---:|---:|
| (2) | $18p$ | 259911779631959501170886992896000 |
| (3) | $20$ | 5143994844546520682072832000000 |

The earlier comparison covers $k\ge278$. The divisor-three case covers $245$ and every other required $k$ with $3\mid p$. This proves [the theorem](../formal/Erdos176/Interlace/Odd.lean). The independent calculation verifies the 22 comparisons at all 286 candidate minima and tests the scalar inequality for 32,791 pair totals.

~~~sh
python3 pruebas/interlace.py
cd formal
lake build Erdos176.Interlace.Odd
~~~
