# Cancelling a periodic part of the window sums

Alejandro Perez-Valseca · 20 December 2026 · [Python integer comparison](../pruebas/kernel.py) · [Second calculation](../pruebas/kernel_audit.py)

**Theorem.** [Goss's conjectured bound](https://zenodo.org/records/21430486) holds for all $k\ge386$. For $k\equiv3\pmod4$ it holds from $k=319$. In particular the [periodic lower bound](../RESULTS.md#the-counterexample) gives

```math
N(2^m-1,2)=(2^m-1)^2\qquad (m\ge9).
```

This includes **$N(511,2)=261\,121$**. We use the [two-diagonal theorem](twin.md) from $818$ and the [even case](goss.md#even-lengths). The remaining comparisons concern odd $191\le k < 818$.

The [centered tests](center.md) measure how strongly a progression sum correlates with the deviations of its entries from their column means. The main idea here is to remove a periodic part from the progression sum **before** applying those tests. Pairing steps $d$ and $k+1-d$ cancels almost all of the resulting interior terms.

The [later finite average](smooth.md) gives a related upper bound in Lean. It replaces the infinite geometric series by finitely many integer weights and combines the row and boundary errors in one square.

## 1. Notation

Write $n=k^2$, $p=k+1=2h$, $q=k-1$, $t=kq$. Suppose $f$ is a string of $n$ signs, indexed from zero, whose $k$-term progression sums are all signs. Use all pairs $(a,d)$ with $d\ne0$ and $0\le a,a+kd < n$. Inner products without subscripts sum over these pairs, including both orientations. Put

```math
X_i(a,d)=f(a+id),\qquad Z=\sum_{i=0}^k X_i,\qquad 2B=\|Z\|^2.
```

Thus $Z\in\{0,2,-2\}$ and $ZX_0=ZX_k=Z^2/2$ pointwise. For $x=ck+u$, $0\le u < k$, the allowed nonzero steps from $x$ are $D_x^*=D_x\setminus\{0\}$, where $D_x=[-c,q-c]\cap\mathbb Z$.

Use the $p$-periodic vector of column means

```math
v_b=\frac1q\sum_{l=0}^{q-1}f(b+lp),\qquad
v_*=\sum_{b=0}^{p-1}v_b^2,\qquad
e_x=f(x)-v_x.
```

Set $e_x=0$ outside the square. For any proper positive divisor $g$ of $p$ the average of $v$ on each class modulo $g$ has magnitude at most $2/q$. Indeed its $p/g$ columns interlace to give $pq/g$ terms of step $g$. Partition them into blocks of length $q$, each extendible on one side to a $k$-term progression.

Write $W=W_0$ in the [strip notation](center.md#1-the-input-from-the-cycle). We have

```math
W=q^2(p-v_*),\quad
\sum_{x < n}e_x^2\le V=W/q+4,\qquad
\sum_{x < n}|e_x|\le L=W/q+2.
```

On $[0,pq)$ the last two sums both equal $W/q$, and the $e_x$ sum to zero in each column. Only the site $pq$ remains.

## 2. A periodic smoothing

Fix an integer $2\le m\le p/16$, put $\tau=m(m-1)$ and $\rho=1-1/m$. For $d\bmod p$ use the operator $D_d u(x)=u(x)-u(x-d)$ on the circle. Its adjoint is $D_{-d}$. Define

```math
Y_d(x)=\frac{v_x+v_{x-d}}2,\quad
K_d(x)=\sum_{l\in\mathbb Z}\frac{\rho^{|l|}}{2m-1}Y_d(x-ld),\quad
G_d=\tau D_{-d}K_d.
```

The weights sum to one, so $|K_d|\le1$. Substitution in the geometric series gives $K_d+\tau D_d D_{-d}K_d=Y_d$, hence

```math
P_d:=Y_d-K_d=D_dG_d,\qquad
K_{-d}(x)=K_d(x+d),\qquad G_{-d}=-G_d.
```

Also $\sum_{x\bmod p}v_x G_d(x)=0$. To see this, the map $v\mapsto G_d$ is the product of the symmetric smoothing operator and $\tau(T_d-T_{-d})/2$, where $T_du(x)=u(x-d)$. These commute and the second is skew-symmetric.

Write $\mathcal K=\sum_{d=1}^{p-1}\sum_{x\bmod p}K_d(x)^2$ and define $\mathcal G$ similarly. We claim

```math
\mathcal K+\mathcal G/\tau
\le \left(\frac{p}{2m}-\frac78\right)v_*+\frac{4p^2}{q^2}.
\qquad (1)
```

For each $d$, the left side's contribution equals the cyclic inner product of $K_d$ and $Y_d$. Expand this as a weighted sum of $\sum_x v_x v_{x-ld}$, with weights

```math
b_0=\frac1{2m},\qquad b_l=\frac{2m-1}{4m^2}\rho^{|l|-1}\quad(l\ne0).
```

First sum over all $d\bmod p$, including zero. When $p\mid l$ the inner products sum to $pv_*$. Otherwise the sum is $p$ times the squared norm of the vector of averages of $v$ modulo $\gcd(l,p)$, at most $4p^2/q^2$ by Section 1. For the tail of the weights at multiples of $p$,

```math
\sum_{a\ne0} b_{ap}=
\frac{2m-1}{2m}\frac{\rho^{p-1}}{\sum_{r=0}^{p-1}\rho^r}
\le\frac{1}{8p}.
```

Indeed $\sum_{r=0}^{p-1}\rho^{-r}\ge p(1+(p-1)/(2(m-1)))\ge8p$. Subtracting the $d=0$ contribution $v_*$ proves (1).

## 3. Cancellation at complementary steps

On directed progressions write $K(a,d)=K_d(a)$, and likewise $P(a,d)=P_d(a)$. Both are unchanged by reversal. The following two estimates will be used together.

```math
\|K\|^2\le k\mathcal K,\qquad
\langle Z,P\rangle\le
2\big(\sqrt t+\sqrt V+\sqrt{v_*}\big)\sqrt{\mathcal G}+4\sqrt{tp}.
\qquad (2)
```

For the first, the number of positive starts at step $d$ is $M_d=n-kd$ for $1\le d\le k$, including $M_k=0$. Combine the lists for $d$ and $p-d$. In terms of the squared vector $K_d$, one begins at zero and the other at $d$ modulo $p$. As $M_d\equiv d+1\bmod p$ and $M_d+M_{p-d}=(p-3)p+2$, together they cover $p-3$ full cycles plus the residues $0,d$. Their sum is bounded by $k\sum_x K_d(x)^2$. Sum over $d$ to count both orientations.

For the second, put $S_f(r,d)=\sum_{i=0}^{k-1}f(r+id)$ and $f^*(x)=f(n-1-x)$. The exact identity is

```math
\begin{aligned}
\frac12\langle Z,P\rangle
={}&\sum_{x=0}^{n-1} f(x)G_{\lfloor x/k\rfloor+1}(x)\\
&+\sum_{d=1}^{q}\sum_{r=0}^{d-1}
 \big(S_{f^*}(r,d)G_d(d-r)-S_f(r,d)G_d(r-d)\big).
\end{aligned}
\qquad (3)
```

To verify it, fix $d>0$ and a site $x$. Sum $P_d(x-id)$ over all slots $i$ where $x$ lies on the progression. A full cycle would sum to zero. Cutting at the left edge, when $x < kd$, leaves $G_d(x)-G_d(r-d)$ with $r=x\bmod d$. Cutting at the right edge, when $n-1-x < kd$, adds $G_d(d-r')-G_d(x)$ with $r'=(n-1-x)\bmod d$. The two corrections add even when both cuts occur.

For $c=\lfloor x/k\rfloor$, the coefficient from the terms evaluated at $x$ is $\sum_{d>c}G_d(x)-\sum_{d>q-c}G_d(x)$, with both sums ending at $q$. By $G_{p-d}=-G_d$ this equals $G_{c+1}(x)$. The remaining terms group into the two boundary progressions in (3).

For the first sum in (3), write $f=e+v$. Each row $c$ visits $p-1$ distinct residues, missing only $-c-1$. The $e$ contribution is at most $\sqrt{V\mathcal G}$. By skew-symmetry the $v$ contribution is the negative of the sum of the missing terms, bounded by $\sqrt{v_*\mathcal G}$.

For the second sum in (3), the $t$ progression sums have square one. Enlarge the sum of the squares of their coefficients by including $d=k$. Pair the positive indices at $d$ with the negative ones at $p-d$. By skew-symmetry in the step, the enlarged sum is

```math
\mathcal G+\sum_{d=1}^{p-1}\big(G_d(d)^2-G_d(0)^2\big).
```

This replaces one coordinate $G_d(0)$ by $G_d(d)$ for each $d$. Their difference is $P_d(d)$, bounded by two. The norm is thus at most $\sqrt{\mathcal G}+2\sqrt p$. This proves (2).

## 4. Four slots

Let $E_i=e_{a+id}$, including the zero extension, and put

```math
A=E_0+E_k,\qquad A'=E_{-1}+E_p,\qquad
H=Z-\alpha A+\beta A'-K,\qquad
\alpha=\frac23,\quad\beta=\frac16.
```

We first check

```math
\langle Z,E_0-E_{-1}\rangle\ge W.
```

Collect the terms multiplying $e_x$. When $y=x+pd$ fits, the difference of the two consecutive $Z$ values is $f(x)-f(y)$. If $y$ falls outside, the single term $e_xZ(x,d)$ is nonnegative, since $e_x$ has the sign of $f(x)$ or is zero. In each column the ordered pairs in the first $pq$ positions contribute $q^2-F_0(b)^2$, where $F_0(b)=qv_b$. Pairs using the last site contribute nonnegatively. This proves the claim.

The two endpoint correlations with $Z$ agree by reversal, and $2\langle Z,E_0\rangle=2B-2\langle Z,Y\rangle$ where $Y(a,d)=Y_d(a)$. As $\alpha-\beta=1/2$, the terms involving $Z$ in the expansion of $`\|H\|^2`$ are bounded by $2\langle Z,P\rangle-4\beta W$.

Here are bounds for the other terms.

```math
\begin{aligned}
\|A\|^2&\le 2(q-1)V+20k,&
\|A'\|^2&\le 4qV,\\
\langle A,A'\rangle&\ge-2(6L+2V),\\
|\langle A,K\rangle|&\le2(2k+L),&
|\langle A',K\rangle|&\le2(2k+2L).
\end{aligned}
\qquad (4)
```

* For $A$, the two ends of a progression range over all ordered distinct pairs in a column modulo $k$. Each such column has $f$-sum of magnitude one and visits all but one residue modulo $p$. Its $e$-sum therefore has magnitude at most $2+p/q$, with square at most ten. Expanding the norm gives the first bound. An exterior site occurs at most $q$ times per role, giving the second.
* For $x$ fixed let $D'_x$ contain the steps with $x+pd$ in the square, including zero. This is a subinterval of $D_x$ of size $q$ or $k$. The sum of $e_{x+d}$ on it has magnitude at most $2+(2+p/q)\le6$, by completing the $f$ sum to a $k$-term progression and the $v$ sum to a period. Removing zero gives $\langle E_{-1},E_0\rangle\ge-6L-V$. The product of $E_{-1}$ with $E_k$ sums over ordered distinct pairs modulo $p$, giving at least $-V$. Reversal proves the cross bound.
* To estimate $\langle E_0,K\rangle$, complete the steps to $1,\ldots,p-1$ modulo $p$. Their sum depends only on the residue of $x$ and cancels against $e_x$ except at $pq$, where its contribution has magnitude at most $2k$. Removing the single added step costs at most $L$. For $E_{-1}$ the summands are $K_d(x+d)$ and at most two steps need removing. Use reversal again.

Combine (1)–(4) and $4c\sqrt{\mathcal G}\le k\mathcal G/\tau+4\tau c^2/k$, where $c=\sqrt t+\sqrt V+\sqrt{v_*}$. This yields

```math
\begin{aligned}
\|H\|^2\le{}&
-4\beta W+\alpha^2(2(q-1)V+20k)+4\beta^2 qV\\
&+4\alpha\beta(6L+2V)+4\alpha(2k+L)+4\beta(2k+2L)\\
&+k\left(\left(\frac{p}{2m}-\frac78\right)v_*+\frac{4p^2}{q^2}\right)
+\frac{4\tau c^2}{k}+8\sqrt{tp}.
\end{aligned}
\qquad (5)
```

## 5. The remaining correlation

Return to the [centered tests](center.md#2-reading-a-progression-from-inside) $U_j$ on $A_j=[pj,p(q-j))$, now using $j\ge1$ and $4(j+1)\le p$. Put $s_j=q-2j$. At $x=a+jd\in A_j$ with $d\in D_x^*$, $U_j=s_j f(x)-F_j(x\bmod p)$, where $F_j$ is the column sum in the strip. Elsewhere $U_j=0$. Its magnitude at $x$ is $M_j(x)=s_j-f(x)F_j(x\bmod p)$, and $\sum_{x\in A_j} M_j(x)=W_j$.

For either endpoint, $\langle U_j,E_i\rangle\le W_j$ for $i=0,k$. Indeed the $f$ part contributes at most zero by completing the step set to $D_x$ and using a $k$-term progression. For the $v$ part complete the steps to a full period. The completed sum depends only on $x\bmod p$ so it vanishes against the centered coefficients. The zero step vanishes in the same way, leaving one term of magnitude at most one per $x$. This argument for periodic terms also gives $|\langle U_j,K\rangle|\le W_j$ because the summands $K_d(x-jd)$ are periodic in both variables.

For the two exterior slots we need lower bounds. The index $x+(p-j)d$ is valid and runs over a $k$-term progression when zero is included. This gives $\langle U_j,E_p\rangle\ge-3W_j$, allowing two for the $f$ part and one for the periodic part.

At $x-(j+1)d$ some terms can be absent. Let $N_j$ be the total number of absent terms over $x\in A_j$, $d\in D_x^*$. At a fixed $x$, if $a$ steps are absent, the valid consecutive segment including zero extends to a $k$-term progression of step $j+1$ inside the square, since each residue class has at least $k$ sites. The lower estimate for the $f$ part loses at most $a$ per unit of $M_j(x)$ and the periodic part loses at most another $a$. Hence $\langle U_j,E_{-1}\rangle\ge-3W_j-4s_jN_j$.

Only the first and last rows of the strip can lose steps. For $b=0,\ldots,p-1$ in the first row the loss is $\max(0,\lceil(u-b)/(j+1)\rceil)$ with $u=\max(0,q-j^2-3j)$. This follows from $x=pj+b$ and the largest step $q-\lfloor x/k\rfloor$. Reflecting the last row gives the same formula with $b=1,\ldots,p$. Thus

```math
N_j=2\sum_{a=1}^u\left\lceil\frac{a}{j+1}\right\rceil-\left\lceil\frac{u}{j+1}\right\rceil .
```

Use $\langle Z,U_j\rangle\ge(\sqrt{2ps_j}-p-2j)W_j$ from the [column estimate](center.md#3-a-lower-bound-in-one-column). In the definition of $H$ we lose at most $2\alpha+6\beta+1=10/3$ units per $W_j$, plus the missing sites. We get

```math
\langle H,U_j\rangle\ge
(\sqrt{2ps_j}-p-2j-10/3)W_j-\tfrac23 s_jN_j .
\qquad (6)
```

## 6. The finite comparison

The squared norms $q s_jW_j$ and the cross bounds $\langle U_i,U_j\rangle\le s_iW_j$ for $i < j$ are [unchanged](center.md#4-cross-terms). For any nonnegative $c_j$, expand the squared norm of $H-\sum c_j U_j$ and apply (6).

```math
\begin{aligned}
\|H\|^2&\ge \sum_{j\ge1}
 c_j\left((2r_j-q s_jc_j)W_j-\tfrac43s_jN_j\right),\\
r_j&=\sqrt{2ps_j}-p-2j-10/3-\sum_{1\le i < j}s_i c_i .
\end{aligned}
\qquad (7)
```

For the strip estimates use both [diagonal counts](twin.md#4-converting-the-count-to-variance) and $W_j\ge W-8pjs_j$. To see the latter, delete $2j$ signs per column. If $b$ is the minority count among those deleted, at most $s_j(2j-b)+b(2j-b)\le2js_j$ unordered opposite pairs are lost since $s_j\ge2j$. Each contributes four units.

The [integer calculation](../pruebas/kernel.py) proceeds as follows.

1. Bound $W$ below by the strip estimate at zero and above by $\min(pq^2,2B)$ using the [upper bound for $B$](twin.md#1-an-upper-bound-with-decreasing-weights). Partition this integer range into at most 128 consecutive intervals.
2. On each interval substitute the upper end for $W$ in $V,L$ and the lower end in $v_*$ and $-4\beta W$. Round the positive bounds and square roots up. Choose $2\le m\le p/16$ by comparing adjacent values of the two terms in (5) involving $m$.
3. In (7) take $c_j$ to be a multiple of $1/(qR)$, with $R=10^5$. Round the positive square root down to a multiple of $1/R$, round $10/3$ and each $s_i c_i$ up to that precision and call the resulting lower bound for $r_j$ the number $r'_j$. Use $c_j=\lfloor Rr'_j/s_j\rfloor/(qR)$ until the first nonpositive weight. Round each $\tfrac23s_jN_j$ up to a multiple of $1/R$. Every retained coefficient of $W_j$ is positive, so use the lower end of the interval for the estimate involving $W$.
4. A strict excess of (7) over (5) on every interval gives a contradiction.

~~~sh
python3 pruebas/kernel.py
python3 pruebas/kernel_audit.py
~~~

Of the 314 odd lengths tested, the last inconclusive lengths are $315$ for even $h$ and $385$ for odd $h$. The [second calculation](../pruebas/kernel_audit.py) uses fractions and direct counts at the edges. It also checks the smoothing identities and equation (3) on finite examples. Applying the [two-diagonal theorem](twin.md) above this range completes the proof.
