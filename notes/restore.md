# Restoring the outer rows and restricting the opposite step

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Restore/Band.lean) · [Independent arithmetic](../pruebas/restore.py) · [Proof guide](square.md)

**Theorem.** For every $k\ge226$, $N(k,2)\le k^2$. The same bound holds when $5\mid k+1$ and $k\ge164$, or when $7\mid k+1$ and $k\ge195$.

The [previous proof in Lean](quartets.md) starts at 242. Here we reach the threshold of the [earlier calculation using column averages](edges.md) with a uniform count of steps. All the inequalities below, including the nine numerical comparisons, are checked in the Lean kernel.

## 1. Correlation with the full column

Write $p=k+1$, $q=k-1$, $n=k^2$. Use the [centered tests](projection.md#1-correlations-at-the-two-exterior-positions) $U_j$ on directed progressions. The strip $A_j=[pj,p(q-j))$ has column height $s=q-2j$. Inside one column let $V$ denote the sum of its signs in $A_j$ and $H$ the sum in $A_0$. Write $t=|V|$. At $x$ put $M_x=s-f(x)V$ and use the initial reading $T_x=f(x)\sum_d Z(x,d)$, where $Z$ is the sum of all $k+1$ signs and $d$ runs over the nonzero steps with $0\le x+kd < n$.

The [restored-row argument](reverse.md#3-restoring-deleted-rows-in-the-correlation-estimate) is particularly short without a choice of majority sign. In the full column the sum of the $T_x$ is at least $(q^2-H^2)/2$. Each $T_x$ is at most $q$ because the first slot contributes $q$ and each other slot contributes zero or $-2$. Removing $2j$ sites therefore leaves

```math
2\sum_x T_x\ge q^2-H^2-4jq.
```

Also $T_x\ge-2-f(x)H$ by the single-site bound on the full column. Multiply this by the nonnegative weight $t-f(x)V$ and add $(s-t)T_x$. Using $f(x)^2=1$ gives the [weighted estimate](../formal/Erdos176/Restore/Weighted.lean)

```math
\sum_x M_xT_x\ge(s-t)\left(\sum_x T_x+VH-2t\right).
```

Since $(H-V)^2\le4j^2$, the last two estimates imply

```math
2\sum_x M_xT_x\ge(s-t)\big((s+t)^2-2(p-2j)t-8j^2\big).
```

Choose $w_j=\lfloor\sqrt{128(pq-4jk)}\rfloor-8p$. Using $(8(s+t-p)-w_j)^2\ge0$ gives $(w_j+16j)(s^2-V^2)\le8\sum_x M_xT_x$. Shifting the reading to slot $j$ costs at most $2j$ per unit of mass. Summing over the columns gives the [new correlation](../formal/Erdos176/Restore/Signal.lean)

```math
8\langle U_j,Z\rangle\ge w_jW_j,\qquad W_j=\sum_b(s^2-F_j(b)^2).
```

## 2. At most $i$ extra steps

Fix $1\le i\le j$ with $4(j+1)\le p$. In the [reversed product](mirror.md), an extra step $d$ at a fixed site $y$ satisfies

```math
|d| < k,\quad y+(k-i)d\in[0,n),\quad y+kd\notin[0,n).
```

Only steps with $y+(k-i-j)d\in A_j$ contribute. Suppose two such steps $a,b$ satisfy $b-a\ge i$. Then

```math
y+ka\le y+(k-i)b < n,\qquad y+kb\ge y+(k-i)a\ge0.
```

Thus $y+ka < 0$ and $y+kb\ge n$, so $b-a>k$. The two sites required in $A_j$ are more than $k(k-i-j)$ apart. But the strip has length $k^2-1-2j(k+1) < k(k-i-j)$. This contradiction proves the [bound of $i$ steps](../formal/Erdos176/Restore/Edges.lean), since the steps are integers. The [sum over these incidences](../formal/Erdos176/Restore/Omitted.lean) can now be taken with the site fixed.

## 3. Keeping the heights

Write $s_i=q-2i$, let $R$ be reversal and put $D_{ij}=\langle U_j,U_i+RU_i\rangle$. For $1\le i < j$ the same-orientation contribution is at most $s_iW_j$. The complete reversed product costs at most $s_iW_j$ and the two restrictions add at most $2i s_iW_j$ and $2i s_jW_i$. For $i=j$ the same-orientation term is $q s_jW_j$. Thus

```math
D_{ij}\le (2+2i)s_iW_j+2i s_jW_i\quad(i < j),\qquad
D_{jj}\le(k+4j)s_jW_j.
```

For the ramp weights $v_j$ with $v_0=0$ set $b_0=0$ and for $j>0$ take

```math
b_j=\left\lceil\frac{v_j}{k}\left((k+4j)s_jv_j
+4\sum_{1\le i < j}(i+1)s_iv_i+4j\sum_{i>j}s_iv_i\right)\right\rceil .
```

The [exact expansion](../formal/Erdos176/Restore/Height.lean), using $D_{ij}=D_{ji}$, gives $`\|\sum_j v_j(U_j+RU_j)\|^2\le2k\sum_j b_jW_j`$. This replaces the old coefficients in the [finite projection](projection.md#2-a-lower-bound-for-the-square).

## 4. Nine comparisons

Use the [same average and allocation](projection.md#4-integer-comparison) with the two new coefficients $w_j,b_j$. The [parameter file](../formal/Erdos176/Restore/Parameters.lean) checks the integer square-root witnesses.

| Lengths | Variance bound | $M$ | Ramp multiplier | $C$ |
|---|---|---:|---:|---:|
| 164, 169, 174 | Divisor 5 | 10 | 32 | 2450 |
| 195, 202 | Divisor 7 | 10 | 35 | 2700 |
| 231, 235 | [Quartets](quartets.md) | 11 | 35 | 2800 |
| 241 | [Shifted and joint](interlace.md) | 11 | 35 | 2900 |

The heavy main diagonal at 241 is covered by the [existing estimate](diagonal.md). The other odd lengths between 226 and 241 have $3$, $5$ or $7$ dividing $k+1$. The independent calculation verifies all nine strict inequalities at a total of 112 breakpoints. A separate interval sweep counts the extra steps at every site for 390 pairs of slots. This gives five more lengths from the original list of 1,724 by the analytic method, namely $169,195,231,235,241$.

~~~sh
python3 pruebas/restore.py
cd formal
lake build Erdos176.Restore.Band
~~~
