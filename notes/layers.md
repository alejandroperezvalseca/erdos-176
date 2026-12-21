# Comparing error counts across nested strips

Alejandro Perez-Valseca · 21 December 2026 · [Theorem in Lean](../formal/Erdos176/Layers/Bound.lean) · [Integer calculation](../pruebas/layers.py) · [Independent checks](../pruebas/layers_audit.py) · [Proof guide](universal.md)

**Theorem.** For every $k\ge158$ we have $N(k,2)\le k^2$. The [earlier reduction](../formal/Erdos176/Bias/Reduction.lean) leaves exactly seven lengths in this range. Here we treat $163,165,171,175,177,183,187$ by inequalities and small integer comparisons. Lean checks the entire range with `propext`, `Classical.choice` and `Quot.sound`.

The main observation is that two adjacent strips in a fixed pair of columns differ in just four signs. An error count that is large in one strip therefore stays large in the next. The comparison below keeps this constraint while minimizing over the possible column sums. Two refinements of the preceding [projection argument](coupling.md) supply the needed margin.

## 1. Moving the reading along a progression

Suppose an avoiding string exists, indexed from zero. Write $p=k+1=2h$, $q=k-1$, $n=k^2$, $A_j=[pj,p(q-j))$, $s_j=q-2j$. We use $0\le j\le10$. Let $F_j(b)$ be the sum of column $b$ modulo $p$ on $A_j$, and define

```math
W_j=\sum_b(s_j^2-F_j(b)^2),\qquad R_j=\sum_b(s_j-|F_j(b)|).
```

For $x\in A_j$ abbreviate $F=F_j(x\bmod p)$, $M_j(x)=s_j-f(x)F$, $X_j(x)=f(x)M_j(x)$. Put $`D_x=\{d:0\le x+kd < n\}`$ and $`D_x^*=D_x\setminus\{0\}`$. In the [directed progression space](projection.md#1-correlations-at-the-two-exterior-positions) let $Z$ be the sum of the $p$ signs, and $U_j$ the vector equal to $X_j(x)$ at $(x-jd,d)$ for $x\in A_j$, $d\in D_x^*$, and zero elsewhere. Write $\rho$ for reversal, $E_j=\langle U_j,Z\rangle$. Put

```math
\begin{aligned}
W_j(t)&=s_j^2-t^2,\\
S_j(t)&=4(s_j-t)(s_j^2+t^2-4t-8j^2)-16jW_j(t),\\
S_j&=\sum_b S_j(|F_j(b)|),\qquad e_j=8E_j-S_j .
\end{aligned}
```

For $0\le i < j$ keep the following contributions of the entering and leaving signs.

```math
\begin{aligned}
B_{ji}&=\sum_{x\in A_j}M_j(x)\left(1+f(x)\sum_{d\in D_x} f(x+(i-j)d)\right),\\
L_j&=\sum_{x\in A_j}M_j(x)\left(1-f(x)\sum_{d\in D_x} f(x+(p-j)d)\right).
\end{aligned}
```

Each inner sum runs along a $k$-term progression and is a sign, so these quantities are nonnegative. Put $P_j=\sum_{1\le i < j}B_{ji}$. We claim

```math
e_j\ge8(B_{j0}+P_j+L_j),\qquad 1\le j\le10. \qquad (1)
```

Indeed, write $T_x=f(x)\sum_{d\in D_x^*}Z(x,d)$. The [restored rows](restore.md#1-correlation-with-the-full-column) give, in a column with $t=|F_j(b)|$,

```math
8\sum_x M_j(x)T_x\ge S_j(t)+16jW_j(t).
```

Moving from slot zero to slot $j$ adds the sites with offsets $-j,\ldots,-1$ and removes those with offsets $p-j,\ldots,p-1$. We can include the zero step in the difference since the added and removed signs then coincide. The worst change is $-2jM_j(x)$, and $\sum_x M_j(x)=W_j$ over the strip. Retain the surplus from every added site and from the first removed site. This gives (1). See [the telescoping identity](../formal/Erdos176/Layers/Drift.lean) and [the column sum](../formal/Erdos176/Layers/Reading.lean).

A second use of the entering sites gives

```math
\langle U_j,U_i\rangle\le s_i(B_{ji}-W_j),\qquad
\langle U_j,H\rangle\le q B_{j0},\quad H=U_0+\rho U_0. \qquad (2)
```

To see the first bound, the sign part of $U_i$ contributes $s_i(B_{ji}-2W_j)$ after removing $d=0$. For fixed $x$, summing the column part over all $p$ step residues gives a constant depending only on the column of $x$. It disappears because the $X_j$ sum to zero in that column. Of the two omitted step residues, zero has the same cancellation and the other costs at most $s_i W_j$ in total. For the second bound use $i=0$ and [the reversed estimate](../formal/Erdos176/Smooth/Indexed.lean) $\langle U_j,\rho U_0\rangle\le qW_j$. This proves [(2) in Lean](../formal/Erdos176/Layers/Forward.lean).

For the two exterior positions let $J$ be the vector in [the earlier projection](projection.md). Put $r_j=\max(0,k-(j+1)^2)$, $N_j=\lfloor r_j(r_j+1)/(j+1)\rfloor$, $D_j=16s_jN_j$. On the later side the sign part summed over $D_x^*$ contributes exactly $-qL_j$. At most one site per $x$ is missing, costing $2qW_j$. The periodic column part costs another $qW_j$. Together with the [earlier side](../formal/Erdos176/Smooth/Early.lean) this gives the [exterior estimate](../formal/Erdos176/Layers/Later.lean)

```math
\langle U_j,J\rangle\ge -q(6W_j+4s_jN_j+L_j).
```

Use $Y=6AqZ-3AH+AJ-3K$ with $A,K$ from [the first-shift argument](coupling.md#2-a-smaller-endpoint-coefficient). The existing bound $|\langle U_j,K\rangle|\le2AqW_j$ gives

```math
\begin{aligned}
4\langle U_j,Y\rangle&\ge Aq(3S_j-48W_j-D_j+24P_j+C_j),\\
C_j&=3e_j-12B_{j0}-4L_j-24P_j\ge0,\qquad 2C_1\ge3e_1 .
\end{aligned}
\qquad (3)
```

Both inequalities for $C_j$ follow from (1), with $P_1=0$. Here and below $j$ is positive in the weighted tests. See [the combined estimate](../formal/Erdos176/Layers/Signal.lean).

## 2. Total omissions in a column

Fix $1\le i\le j\le10$ and write $r=i+j$, $g=k-r$. In the product of $U_j$ with $\rho U_i$, the opposite site from $x$ is $y=x+gd$. The [two kinds of omissions](restore.md#2-at-most-i-extra-steps) are as follows.

* At a fixed $x\in A_j$, a step in $D_x^*$ can have $y\notin A_i$. Let $H_x$ count these steps. Each costs at most $2s_iM_j(x)$.
* At a fixed $y\in A_i$, reversing the step can give $y+gd'\in A_j$ with $y+kd'\notin[0,n)$. Count the extra steps used in the reversed product by $H'_y$. Each costs at most $2s_jM_i(y)$.

The pointwise bounds are $H_x,H'_y\le i$. We also bound their sums over one column. Define

```math
\begin{aligned}
T(\alpha,b)&=2\sum_{t=0}^{i-1}
  \max\left(0,\left\lfloor\frac{b+r-1-gt}{r}\right\rfloor-\alpha\right),\\
\delta^L_{ij}&=\max(0,i s_j-T(j,pi+1)),\\
\delta^D_{ij}&=\max(0,i s_i-T(i,pi-r)).
\end{aligned}
```

Write a site as $X=p\ell+b_0=kc+u$ with $0\le b_0 < p$ and $0\le u < k$. Then $c\ge\ell$. For the reflected site $n-1-X$ the quotient by $k$ equals $q-c$ and is at least $q-1-\ell$. Thus each orientation has an available row index $\ell$ or $q-1-\ell$, with the same range $\alpha,\ldots,q-1-\alpha$.

For the first kind of omission, consider a step leaving the bottom of the strip. Write it as $d=-c+t$ with $t\ge0$. Since $X+gd=u+rc+gt$, we have $r\ell+gt < pi$ at the bottom. For the other end, reflect and use the threshold $pi+1$ because $n-1=pq$. The [endpoint inequalities](../formal/Erdos176/Mirror/Rim.lean) for the smallest legal step $-c$ show that adding $i$ to this step already reaches the threshold, so $t < i$ in both orientations.

For the second kind, consider a step leaving the square at the top. Write it as $d'=k-c+t$ with $t\ge0$. The opposite site is at least $rc+gk+gt$ and at most $p(q-j)$, where the weak upper bound includes the reflected case. Since $p(q-j)-gk=pi-r-1$, we obtain $r\ell+gt < pi-r$. Here $\ell\ge i$, which again forces $t < i$.

For fixed $t$ the number of admissible rows is at most the summand in $T$ before doubling. This proves $\sum H_x\le T(j,pi+1)$ and $\sum H'_y\le T(i,pi-r)$ in each column. Lean checks the [coordinates](../formal/Erdos176/Layers/Coordinates.lean), [departures](../formal/Erdos176/Layers/Departures.lean) and [arrivals](../formal/Erdos176/Layers/Arrivals.lean).

A column with absolute sum $t$ satisfies $M_j(x)\ge s_j-t$. By summing $M_j(x)(i-H_x)$ we get

```math
\sum_x M_j(x)H_x\le iW_j(t)-\delta^L_{ij}(s_j-t).
```

The same argument applies to $H'_y$. The [reflected product](../formal/Erdos176/Layers/Reflected.lean) therefore satisfies

```math
\begin{aligned}
\langle U_j,\rho U_i\rangle
&\le s_i W_j+2s_i(iW_j-\delta^L_{ij}R_j)
       +2s_j(iW_i-\delta^D_{ij}R_i).
\end{aligned}
```

For $i < j$ the term $s_iW_j$ cancels in (2). For $i=j$ use $`\|U_j\|^2=q s_jW_j`$ and $q+1=k$. Define

```math
\begin{aligned}
d_{ji}&=\begin{cases}
  2\delta^L_{ij}&i < j,\\
  \delta^L_{jj}+\delta^D_{jj}&i=j,\\
  2\delta^D_{ji}&i>j,
\end{cases}\\
c_j&=v_j\left(k s_j v_j+4\sum_i\min(i,j)s_i v_i\right),\qquad
a_j=2v_j\sum_i d_{ji}s_i v_i .
\end{aligned}
```

Let $T=\sum_{j=1}^{10}v_j(U_j+\rho U_j)$ with $0\le v_j\le B$. The remaining cross terms contribute at most $4kB\sum_j v_jP_j$ because $s_i v_i\le kB$. This gives the [norm bound](../formal/Erdos176/Layers/Norm.lean)

```math
\|T\|^2\le2\sum_j\big(c_jW_j-a_j R_j+2kBv_jP_j\big). \qquad (4)
```

## 3. A polynomial for each column

Use the [32 weights](projection.md#4-integer-comparison) with $A=1202$, $B=1000$, $C=2900$, $D=1$. Put $G=6CA^2q^2$ and $F=B^2kCA^2$. Let $U,Z_*$ be the intercept and slope in [the affine bound](coupling.md#2-a-smaller-endpoint-coefficient), so that

```math
U+Z_*W=B^2k\mathcal A(W)-Fq\big((2q+90)W-48pq-96\lfloor k^2(480+3q)/18\rfloor\big).
```

The square $`\|BkY-6AqT\|^2`$ is nonnegative. Use (3) and (4), together with reversal invariance of $Y$. The terms containing $P_j$ cancel. In the bound for $`\|Y\|^2`$, the [endpoint estimate](coupling.md#1-moving-the-reading) involves $8E_1=S_1+e_1$. The term $3kFqe_1$ is at most $GkBv_1C_1$ by $Bk\le3qv_1$ and (3). These substitutions give

```math
\begin{aligned}
&G\sum_j\left(kBv_j(3S_j-48W_j-D_j)-12(c_jW_j-a_jR_j)\right)\\
&\qquad+3kFq(4(q-4)W_1-S_1)\le k(U+Z_*W_0).
\end{aligned}
```

See [the projection](../formal/Erdos176/Layers/Projection.lean) and [the endpoint cancellation](../formal/Erdos176/Layers/Cancel.lean). Write $a=q-2$. Since $Z_*\ge0$, use $aW_0\le(a-2)W_1+8pa^2$ from [the first trim](coupling.md#3-paying-for-the-initial-variance). With $\epsilon_j=\mathbf{1}_{j=1}$, the coefficients are

```math
\begin{aligned}
b_j&=-aG(48kBv_j+12c_j)+\epsilon_j k\big(12Fq(q-4)a-(a-2)Z_*\big),\\
g_j&=3ka(GBv_j-\epsilon_jFq),\qquad u_j=12aG a_j,\\
Q_j(t)&=b_j W_j(t)+g_j S_j(t)+u_j(s_j-t).
\end{aligned}
```

We have obtained the [upper bound](../formal/Erdos176/Layers/Upper.lean)

```math
\sum_{j,b}Q_j(|F_j(b)|)\le
\mathcal U:=ka\left(U+8paZ_*+G\sum_j Bv_jD_j\right). \qquad (5)
```

## 4. The ordinary pairs and the exceptional pair

Take the [anti-periodic reference word](interlace.md) $w$, fixed for the full square. The set $`I=\{d:w_d\ne w_{2d}\}`$ selects one residue in each pair $d,d+h$. We have $h\in I$. Reserve the pair $h,0$. By the [two diagonal bounds](bias.md#2-a-contribution-known-in-advance), its contribution to (5) at depth $j$ is at least

```math
D_j^*=\min_{0\le t\le 2j+2}Q_j(t)+\min_{0\le t\le 2j+4}Q_j(t),
```

where the minima range over integers. For each of the other pairs let $m_j$ be the number of disagreements with $w$ in its two columns in $A_j$, and $z_j$ the difference of the counts. Put $\alpha_j=2j+2$. We have

```math
0\le m_j\le p,\qquad |z_j|\le\min(m_j,\alpha_j),\qquad
\max(0,m_j-4)\le m_{j+1}\le m_j. \qquad (6)
```

The first two bounds are [the earlier pair bounds](../formal/Erdos176/Interlace/Paired.lean). The last follows by [removing the two outer rows](../formal/Erdos176/Layers/Pairs.lean). The two absolute column sums are $|s_j-m_j+z_j|$ and $|s_j-m_j-z_j|$.

We need a lower bound $`\sum_{d\in I,\ d\ne h} H_j(m_j(d))\ge Y_j`$. There are two cases.

**Even $h$.** Set $\tau_j=\max(3,j+1)$ and use

```math
\begin{aligned}
H_j(m)&=2(12m+4\min(2m,p)+4\min(4m,p)),\\
Y_j&=3(p^2-4)-24(\tau_j+j+3)p-12p.
\end{aligned}
```

In the [four-shift argument](quartets.md) set the error count at the pair $h,0$ to zero. The only affected quartet is $`\{0,p/4,h,3p/4\}`$, since these are also the only solutions of $4d=0$ modulo $p$. For either completed word, the changes summed over these four shifts are at most $2p$. Indeed, the zero shift has no changes and the other three are bounded by summing the three pairwise disagreements of a triple of signs over the base point. Together the words cost at most $4p$. Before division by two the quartet argument counts these changes with coefficient six. The resulting loss in $Y_j$ is at most $12p$. See [the deleted quartet](../formal/Erdos176/Orbit/Charge.lean) and [the sum over the other pairs](../formal/Erdos176/Orbit/Variance.lean).

**Odd $h$.** Here $k=165$ or $177$ and $3\nmid p$. Take $H_j(m)=2m(2s_j-m)$. The pair contributes $H_j(m_j)-2z_j^2$ to $W_j$. Removing the exceptional pair costs at most $2s_j^2$. Thus use $Y_j$ equal to the integer lower bound on $W_j$ from [the two diagonal estimates](bias.md), less $2s_j^2$. If either completed word has alternating sum of magnitude at least $p/2$, round down the right side of (1) there after division by 20. Otherwise use (4) there. The branch is common to all the strips. Both bounds are [proved in Lean](../formal/Erdos176/Layers/Floors.lean).

## 5. The minimum along a chain of strips

For each $m$ set $c=|s_j-m|$ and $l=\min(m,\alpha_j)$. If $c\ge\alpha_j$, then $c\pm z_j$ are nonnegative. The average of the two polynomial values simplifies to

```math
Q_j(c)+\left[-b_j+16jg_j+4g_j(s_j+4-3c)\right]z_j^2 .
```

Minimize this expression at $z_j^2=0$ or $l^2$. When $c<\alpha_j$ use the smaller bound $\min_{0\le t\le 2\alpha_j}Q_j(t)$ for each column. Write $q_j(m)$ for the resulting lower bound on the average in either case.

Choose nonnegative integers $\lambda_j$. Start with $V_{11}(m)=0$ and compute backwards using

```math
V_j(m)=2q_j(m)-\lambda_jH_j(m)
  +\min_{\max(0,m-4)\le m'\le m} V_{j+1}(m').
```

If $\min_{0\le m\le p} V_1(m)\ge0$, then (6) implies that each ordinary pair contributes at least $\sum_j\lambda_j H_j(m_j)$ in total. This is a joint lower bound over all depths. Some of the individual summands before adding the next strip can be negative. Lean includes a zero-weight row at $j=0$, which leaves the minimum unchanged. See [the polynomial reduction and recursion](../formal/Erdos176/Layers/Path.lean) and [the sum over pairs](../formal/Erdos176/Layers/Total.lean).

Adding back the exceptional pair now contradicts (5) whenever

```math
\sum_{j=1}^{10}(D_j^*+\lambda_jY_j)>\mathcal U. \qquad (7)
```

## 6. Reproduction

Use $\lambda_j=\lfloor akU w_j^*/(10^6 p^2)\rfloor$. The entries of both lists start at $j=1$.

| Half-period | $v_j$ | $w_j^*$ |
|---|---|---|
| Even | 380, 348, 312, 276, 239, 186, 154, 117, 87, 47 | 28333, 289702, 160482, 196740, 79715, 22332, 0, 0, 0, 0 |
| Odd | 365, 333, 295, 258, 222, 182, 159, 136, 115, 94 | 3599, 32480, 23288, 17275, 14530, 6889, 0, 0, 0, 0 |

The [kernel checks](../formal/Erdos176/Layers/Seven.lean) verify the nonnegative path minima and the exact differences in (7). The smallest difference is $`89\,358\,054\,064\,080\,630\,352\,473\,117\,137\,772`$ at $163$. The [independent calculation](../pruebas/layers_audit.py) intersects the step intervals directly in 135,080 columns, enumerates 152,620 ordered error counts and propagates the minima from shallow to deep strips. The minimum is zero in both directions for every length. There are nine strict comparisons since the two odd half-periods use two branches each.

~~~sh
python3 pruebas/layers.py
python3 pruebas/layers_audit.py
cd formal
LEAN_NUM_THREADS=1 lake build Erdos176.Layers.Bound
~~~

Together with the [covering argument](../formal/Erdos176/Bias/Reduction.lean), this gives [`Erdos176.goss_from_158`](../formal/Erdos176/Layers/Bound.lean). All 1,724 lengths in the [original list](../pruebas/square_audit.py) lie in its range.
