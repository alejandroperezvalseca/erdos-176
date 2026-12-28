# Using the two orientations together

Alejandro Perez-Valseca · 20 December 2026 · [Python integer comparison](../pruebas/reverse.py) · [Second calculation](../pruebas/reverse_audit.py)

**Theorem.** [Goss's bound](https://zenodo.org/records/21430486) holds for every $k\ge248$. In particular **$N(255,2)=65\,025$**. With the [integer checks](goss.md) at the smaller lengths and the [periodic construction](../RESULTS.md#the-counterexample), this gives the entire family

```math
N(2^m-1,2)=(2^m-1)^2\qquad (m\ge2).
```

We strengthen the [periodic projection](kernel.md) in three steps. A parity count sharpens the estimates for the strip variances. We use the contribution of the deleted rows to improve a correlation. Finally we test a progression simultaneously from its first and last positions.

Write $n=k^2$, $p=k+1=2h$, $q=k-1$. Suppose $k$ is odd and $191\le k < 386$. Assume there is a string of $n$ signs whose every $k$-term progression sums to a sign. We keep the definitions and estimates from [the two diagonals](twin.md) and [the projection](kernel.md). In particular $W_j$ is the sum of the column variances $s^2-F_j(b)^2$ in $A_j=[pj,p(q-j))$, with $s=q-2j$. Write $W=W_0$.

## 1. Parity on the two cycles

In this section $h$ is odd. The two cyclic words $G^0,G^h$ of length $p$ have sums zero and of absolute value at most two, respectively. Let $\Delta(d)$ be the average of their two cyclic change counts. Put $T=\sum_d\Delta(d)\ge p^2/2-1$. Recall the sets $I=\{d:w_d\ne w_{2d}\}$, $A=I^c$, $J=\{d\in A:2d\in I\}$ and $C=A\setminus J$. These use the reference signs $w$ with $w_{b+h}=-w_b$.

Let $E$ be the even residues, $F=E\cap A$, $a=|F|$, and put $M(X)=\sum_{d\in X}\Delta(d)$. Use the abbreviations

```math
e=M(E),\quad r=M(F),\quad i_*=M(I),\quad j_*=M(J),\quad c_*=M(C),
\qquad V_c=\sum_{d\in I}\min(2\Delta(d),p).
```

We claim

```math
V_c\ge 2p^2/9-2\qquad\text{or}\qquad 2i_*+j_*\ge p^2/2-2.
\qquad (1)
```

For one cyclic word $g$ let $u_g=\sum g_i$ and $z_g=|\sum(-1)^i g_i|/p$. Let $z$ be the mean of the two values $z_g$. Counting changes separately among the even and the odd positions gives

```math
e_g=\frac{p^2(1-z_g^2)-u_g^2}{4}.
```

The number of changes at any even shift is at most $(1-z_g)p$, and at an odd shift it is at least $z_g p$. Indeed the number of disagreements with the nearer alternating pattern is $(1-z_g)p/2$. Apply the triangle inequality before and after the shift. Averaging gives the corresponding bounds with $z$. Also $e\le V_c$ by doubling, since $2I=E$ bijectively and $\Delta(2d)\le\min(2\Delta(d),p)$.

The set $I$ is the disjoint union of $E\setminus F$ and $F+h$. Therefore $r\le(1-z)pa$. When $z\le1/2$ we have

```math
V_c\ge\frac{e-r}{1-z}+2zpa,\qquad
V_c\ge\max\left(e,\frac{2z}{1-z}e\right).
\qquad (2)
```

Indeed on even shifts truncation retains at least $\Delta/(1-z)$ and on odd shifts it retains at least $2zp$. For the second estimate, combine the first with $V_c\ge 2zpa$ and the bound on $r$. For $z\ge1/2$ we have

```math
V_c=2(e-r)+pa\ge 2e+(2z-1)pa.
\qquad (3)
```

All these estimates also hold for either individual word with its own parameters.

**Small parity imbalance.** Suppose $z\le39/100$. If both $z_g\le1/2$, apply (2) to each word. For $z_g\le1/3$ use $e_g$, and for $z_g\ge1/3$ use $2z_g e_g/(1-z_g)$. Either gives $V_{c,g}\ge 2p^2/9-2$, because $|u_g|\le2$. The truncation is concave, so $V_c$ is at least the mean of these two bounds.

If one value $z_1$ exceeds $1/2$, use $2e_1$ for that word by (3), and $e_2$ for the other. As $2z_1^2+z_2^2\le8z^2$, their average gives

```math
V_c\ge\frac{3-8z^2}{8}p^2-2\ge 2p^2/9-2.
```

**Intermediate parity imbalance.** For $39/100\le z\le1/2$, averaging the formulas for $e_g$ gives $e\ge(1-2z^2)p^2/4-1/2$. By (2) it suffices to check

```math
\frac{z(1-2z^2)}{2(1-z)}\ge\frac29.
```

The left side is increasing on this interval, since $1-6z^2+4z^3\ge0$, and exceeds $2/9$ at $39/100$.

**Large parity imbalance.** Suppose $z\ge1/2$. Since each $z_g\le1$, their squared sum is at most $1+(2z-1)^2$. Hence $e\ge z(1-z)p^2/2-1/2$. If $a\ge zp/3$, (3) gives $V_c\ge z(2-z)p^2/3-1\ge p^2/4-1$.

Otherwise $i_\ast\ge e-r+zpa$. Doubling maps $C$ bijectively to $F$, so the [perimeter inequality](cap.md#3-odd-half-period) gives $2c_\ast+r\le2pa$. Consequently

```math
c_*-i_*\le (1-z)pa+r/2-e
\le \tfrac32(1-z)pa-e\le 1/2 .
```

Now $2i_\ast+j_\ast=T+i_\ast-c_\ast\ge p^2/2-3/2$. This proves (1).

## 2. Lower bounds in the strips

Use $U,D$ and the error allowances $E_I,E_J$ from [the two grids](twin.md#3-counting-inside-the-strip). For odd $h$ with $3\nmid p$, (1) gives at least one of

```math
2U\ge2p^2/9-2-2E_I,\qquad
8D\ge p^2/2-2-2E_I-E_J.
```

For even $h$ we retain $3U\ge(p^2-2)/4-2E_I$ and can replace $E_I=(2j+5)p$ by $(2j+4)p$. Indeed, among the first-test steps $d\in I$ the signs $w_d=-w_{2d}$ occur equally often. Doubling visits all even residues, paired by the even shift $h$. In each grid each of the two extra excluded endpoint indices for the first role therefore costs at most $h/2$ pairs. This saves $2h=p$ across both grids.

In the $U$ estimate of [the variance conversion](twin.md#4-converting-the-count-to-variance), put $\gamma=2s-h-8(j+1)^2/p$. The two main columns together contribute at least $2s^2-(2+2j)^2-(4+2j)^2$ to $W_j$ and at most $p$ to $U$. Thus

```math
W_j\ge\gamma U+\max\left(0,2s^2-(2+2j)^2-(4+2j)^2-\gamma p\right).
```

Use the smaller result when there are two alternatives. Retain all earlier estimates, including the odd-divisor bound and $W_j\ge W-8pjs$.

## 3. Restoring deleted rows in the correlation estimate

Use $R_j,T_x,G_j,M_j$ from [the centered argument](center.md#3-a-lower-bound-in-one-column). In a fixed column write $t=|F_j(b)|$ and choose a sign $\sigma$ such that $\sigma F_j(b)=t$. Put $u=\sigma F_0(b)$, so $|t-u|\le2j$.

The total of $T_x=f(x)R_0(x)$ in the full column is at least $(q^2-u^2)/2$. Every $T_x$ is at most $q$. Indeed its slot zero gives $q$, and each other slot contributes zero or $-2$ by the row sum over $D_x$. Thus the remaining sites have total at least $(q^2-u^2)/2-2jq$. For an entry of sign $-\sigma$, the [single-site bound](center.md#3-a-lower-bound-in-one-column) on the full column gives $T_x\ge q-p+u$.

Splitting $M_j(x)=(s-t)+(t-f(x)F_j(b))$ and summing in the strip gives

```math
\begin{aligned}
\sum_x M_j(x)T_x
&\ge(s-t)\left(\frac{q^2-u^2}{2}-2jq+t(q-p+u)\right)\\
&\ge(s-t)\left(\frac{(s+t)^2}{2}-(p-2j)t-4j^2\right).
\end{aligned}
```

The last step uses $(t-u)^2\le4j^2$. If $s>t$, divide by $s^2-t^2$ and apply the square inequality to $(s+t)/2+((p-2j)s-4j^2)/(s+t)$. If $s=t$, the centered coefficients vanish. Accounting for $|R_j-R_0|\le2j$ gives, after summing all columns,

```math
\langle Z,U_j\rangle\ge(\sqrt{2pq-4j(p+q)}-p)W_j.
```

Here $U_j$ denotes the test vector, distinct from the scalar $U$ in Section 2. Therefore for the vector $H$ and missing count $N_j$ of [the periodic projection](kernel.md#5-the-remaining-correlation),

```math
\langle H,U_j\rangle\ge
(\sqrt{2pq-4j(p+q)}-p-10/3)W_j-\tfrac23s_jN_j
=: I_j.
\qquad (4)
```

## 4. Pairing opposite orientations

Let $R$ be reversal, $R u(a,d)=u(a+kd,-d)$. It is an isometry and $RH=H$. For $1\le i\le j$ with $4(j+1)\le p$ we claim

```math
\langle U_j,RU_i\rangle
\le (1+2i)s_i W_j+
2\left\lceil\frac{ik}{k-i}\right\rceil s_j W_i.
\qquad (5)
```

Write $x=a+jd$, $b=i+j$, $y=x+(k-b)d$. Start with $x\in A_j$ and $d\in D_x^*$. Pretend first that the reverse test always takes the value $s_i f(y)-F_i(y\bmod p)$, using the strip sum even when $y$ lies outside that strip. The inner product with these values is at most $s_i W_j$. This follows by the [period completion argument](center.md#4-cross-terms), since $0 < k-b\le k$.

Two restrictions can remove this value.

* **The site $y$ is outside $A_i$.** For fixed $x$, at most $i$ steps are lost. To see this, write $x=ck+u$, $0\le u < k$. The first value of $y$ as $d$ runs along $D_x$ is $cb+u\ge jb+j$, using $x\ge jp$. After $i$ increments of $k-b$ it reaches at least $ip$, since $(j-i)(b+1)\ge0$. At the other end use $n-1-x\ge jp+1$ to get the same conclusion with the extra unit needed at the upper boundary. Both ends cannot lose steps simultaneously. That would imply $q(k-b)\ge n-2ip$, and hence $k\le2ip-bq\le4i$, which is impossible. The cost is at most $2i s_i W_j$.
* **The site $y$ is in $A_i$ but $-d\notin D_y$.** Count from $y$. Both $y$ and $y-(k-i)d$ are in the square. For fixed $y$ the interval of such signed steps, including zero, has at most $\lceil k^2/(k-i)\rceil$ members and contains the $k$ steps with $y-kd$ in the square. Therefore at most $\lceil ik/(k-i)\rceil$ extra steps occur. Each determines $x$. Charge the product by $2s_j M_i(y)$ and sum over $y$.

These give (5).

## 5. Integer comparison

Fix a length $l$ and height $a$. Set $w_j=a(l+1-j)$, $Q=100lq$, $c_j=w_j/Q$ for $1\le j\le l$. Use $(l,a)=(11,32)$ for even $h$ and $(10,34)$ for odd $h$. Put $U'=\sum c_j U_j$. Expanding $`0\le\|H-U'-RU'\|^2`$ yields

```math
\|H\|^2\ge 4\sum_j c_j I_j-2\|U'\|^2-2\langle U',RU'\rangle.
\qquad (6)
```

Use $`\|U_j\|^2=qs_jW_j`$ and $\langle U_j,U_i\rangle\le s_iW_j$ for $i < j$ in the first norm, and (5) for every pair in the last term. Round the square root in (4) down to a multiple of $10^{-6}$. The resulting right side is a constant plus a linear combination of $W_1,\ldots,W_l$.

Starting from the last slot, replace any $W_j$ with a negative coefficient by $W_{j-1}$, since deleting rows cannot increase the opposite-pair count. After this operation only $W=W_0$ can have a negative coefficient.

The [calculation](../pruebas/reverse.py) divides the possible integer range of $W$ into at most 1,024 intervals. On each interval it uses the upper endpoint for a negative coefficient of $W$ and the lower bounds from Section 2 for the other terms. It compares (6) to the [upper bound for the same norm](kernel.md#4-four-slots). Multiplication by $3\cdot10^6Q^2$ clears the denominators on the lower side. Strict separation on all intervals rules out the string.

~~~sh
python3 pruebas/reverse.py
python3 pruebas/reverse_audit.py
~~~

Of the 98 odd lengths from 191 through 385 the last inconclusive one is 247. The [second calculation](../pruebas/reverse_audit.py) uses fractions and sums over ordered pairs of slots. It checks the parity comparison on small cycles and counts missing reverse incidences independently. With the [theorem from 386](kernel.md) and the [even case](goss.md#even-lengths), this proves the claimed bound.
