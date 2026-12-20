# Retaining the size of the minority in each column

Alejandro Perez-Valseca · 20 December 2026 · [Exact calculation](../pruebas/profile_bound.py) · [Rational reconstruction](../pruebas/profile_audit.py)

**Theorem.** For $k=207,211,213,217,225,231,235,241$ we have $N(k,2)\le k^2$.

These eight cases complete the [square bound conjectured by Matthew J. Goss, Jr.](https://zenodo.org/records/21430486). The proof below is a written argument with finite integer calculations. The [guide to the whole proof](square.md) covers the other lengths. The final three cases also have a [second proof using column averages](edges.md).

The key observation is that a large loss in the [reversal estimate](edges.md) requires placing many signs of one kind at the ends. For each possible number of minority signs we can bound the loss by sorting a list of integers. Keeping the same number in the correlation estimate saves a second loss.

## 1. Three improvements to the upper bound

We keep the notation and hypotheses of [the periodic projection](kernel.md). In particular $p=k+1=2h$, $q=k-1$, $n=k^2$, $t_0=kq$ and $H=Z-\frac23 A+\frac16 A'-K$. Assume $\ell\le W=W_0\le u$, with $W$ the total column variance. Write

```math
v=\left\lceil p-\frac{\ell}{q^2}\right\rceil,\quad
V=\left\lceil\frac{u}{q}\right\rceil+4,\qquad L=V-2 .
```

These bound the squared norm $v_*$ of the periodic word, the sum of the $e_x^2$ and the sum of the $|e_x|$, respectively.

**The exterior sites.** Separate the square into columns modulo $k+2$. Their lengths are $q-1$ or $q$, since $k^2=(k+2)(k-2)+4$. Each visits distinct residues modulo $p$ and misses at most three. In such a column put $D=\sum |e_x|$ and $U=\sum e_x$. Then

```math
a=\max\left(0,\left\lfloor\frac{\ell/q^2-3}{2}\right\rfloor\right)
\le D,\qquad |U|\le\min(D,b),\quad b=q+5 .
```

Indeed $|e_x|=1-f(x)v_x\ge(1-v_x^2)/2$, yielding the lower bound. Also $|\sum_{c\bmod p}v_c|\le p/q$ since the square splits into $k$ disjoint progressions of length $k$, and the means omit only the final sign. Thus $|U|\le q+3+p/q\le b$. The inequality $\min(D,b)^2\le(a+b)D-ab$ follows by factoring $(D-a)(D-b)$ for $D\le b$ and by monotonicity above $b$.

The two exterior sites of a directed progression, when both present, run through all ordered pairs of distinct positions in the same column modulo $k+2$. Each exterior slot separately uses each position at most $q$ times. Expanding the norm and applying the last inequality gives

```math
\frac12\|A'\|^2\le(q-1)V+\sum U^2
\le(q-1)V+(a+b)L-ab(k+2)=:X .
```

**The row term.** In [the complementary-step identity](kernel.md#3-cancellation-at-complementary-steps), the nonperiodic part of the first sum uses the $e_x$ at the $k$ distinct residues in each row. Skew-symmetry reduces the periodic part to the negative of the contribution at the one missing residue in each row. These coefficient sets are disjoint, and the missing residues $-c-1$ are distinct as $0\le c < k$. One application of Cauchy–Schwarz bounds the sum by $\sqrt{V+v}\sqrt{\mathcal G}$.

**The boundary term.** For $1\le d\le q$ replace $G_d(d)$ by $G_d(0)$ in the term with $r=0$ from the reflected word. This costs at most two per step because $G_d(d)-G_d(0)=P_d(d)$ and the multiplier is a sign. After replacement the indices at $d$ from the reflected word are $0,\ldots,d-1$. The original word at $p-d$ gives indices $d,\ldots,p-1$ after using $G_{p-d}=-G_d$. Missing steps at $k$ can be included with zero coefficients. The boundary sum is at most $\sqrt{t_0\mathcal G}+2q$.

With $c=\lceil\sqrt{t_0}\rceil+\lceil\sqrt{V+v}\rceil$, [the four-slot estimate](kernel.md#4-four-slots) now gives, for any integer $2\le m\le p/16$,

```math
\begin{aligned}
18\|H\|^2 \le {}&
-12\ell+8(2(q-1)V+20k)+X\\
&+8(6L+2V)+48(2k+L)+12(2k+2L)\\
&+18\left[k\left(\frac{p}{2m}-\frac78\right)v+\frac{4kp^2}{q^2}
+\frac{4m(m-1)c^2}{k}+8q\right] .
\end{aligned}
\qquad (1)
```

The calculation divides by 18, rounds the sum of the first two lines up after division, rounds each term in the brackets up, and takes the best $m$ on each interval.

## 2. A score for each possible column sum

In $A_j=[pj,p(q-j))$ each column has $s_j=q-2j$ signs. Write $s=s_j$, $t=|F_j(b)|$ for the absolute column sum and $V_s(t)=s^2-t^2$. The centered weight of a sign is $M_j(x)=s-f(x)F_j(b)$. Return to the inequality just before the square inequality in [the restored-row estimate](reverse.md#3-restoring-deleted-rows-in-the-correlation-estimate). Define

```math
B_j(t)=(s-t)\left(\frac{(s+t)^2}{2}-(p-2j)t-4j^2\right)
-\left(2j+\frac{10}{3}\right)V_s(t).
```

Summing it over columns and using [the bound for missing exterior sites](kernel.md#5-the-remaining-correlation) yields

```math
\langle H,U_j\rangle\ge\sum_b B_j(|F_j(b)|)-\frac23s_j N_j.
```

Set $w_j=36(12-j)$ for $1\le j\le11$, $Q=1100q$ and $U'=\sum_j(w_j/Q)U_j$. Multiply [the two-orientation expansion](reverse.md#5-integer-comparison) by $3Q^2$. Its correlation terms cost a total constant $F=8Q\sum_j w_js_jN_j$. We now account for the two norm terms in that expansion.

Start scalars $C_j$ and arrays $L_j$ on $A_j$ at zero. For $1\le i\le j\le11$, set $\mu_{ij}=6w_iw_j$ if $i=j$ and $12w_iw_j$ otherwise. Let $A_{ij}(x),D_{ij}(y)$ be the two [counts of omitted incidences](edges.md#2-two-counts-independent-of-the-signs), there denoted $L_x,D_y$. Perform the following additions, including both array additions when $i=j$.

```math
\begin{aligned}
 C_j &\gets C_j+\mu_{ij}s_i(1+\eta_{ij}),\qquad
 \eta_{ij}=\begin{cases}q&i=j,\\1&i < j,\end{cases}\\
 L_j(x)&\gets L_j(x)+2\mu_{ij}s_i A_{ij}(x),\\
 L_i(y)&\gets L_i(y)+2\mu_{ij}s_j D_{ij}(y).
\end{aligned}
```

Here $\eta_{ij}$ comes from the same-orientation norm, and the extra one is the complete-step bound for the reversed term. The array additions correspond to the increases $2s_iM_j(x)$ and $2s_jM_i(y)$ per omitted incidence. Thus the loss to subtract is at most $\sum_j(C_j W_j+\sum_{x\in A_j}L_j(x)M_j(x))$.

For a column with $r=(s-t)/2$ minority signs we have $M_j(x)=2r$ on the majority and $M_j(x)=2r+2t$ on the minority. For each column $b$ let $T_b$ be its sum of $L_j$ and $T_b(r)$ the sum of its largest $r$ entries. Put

```math
S_j(t)=12Qw_jB_j(t)-C_j V_s(t)-
\max_{b\bmod p}\big(2rT_b+2tT_b(r)\big).
```

The maximum bounds the loss in every column with this absolute sum. Consequently

```math
3Q^2\|H\|^2\ge -F+\sum_{j=1}^{11}\sum_{b\bmod p}S_j(|F_j(b)|).
\qquad (2)
```

All these scores are integers. The calculation checks their nonnegativity and $S_j(s)=0$.

## 3. Converting the scores into a lower bound

For each $j$ use both $\lambda=0$ and

```math
\lambda=\min_{\substack{0\le t < s\\t\ {\rm even}}}
\left\lfloor\frac{S_j(t)}{V_s(t)}\right\rfloor.
```

Write $R(t)=S_j(t)-\lambda V_s(t)\ge0$. Use the [paired columns](twin.md#4-converting-the-count-to-variance) with total error count $m$ and absolute difference $d$. For $1\le m\le s$ compute

```math
J(m)=\min_d \big(R(|s-m-d|)+R(s-m+d)\big),
```

where $0\le d\le\min(m,2j+2)$ and $d\equiv m\bmod2$. These are exactly the two absolute column sums expressed through their error counts. For the special pair of residues $0,h$ let $J_*$ be the minimum over all such $m,d$ subject also to $|s-m-d|\le2j+2$ and $s-m+d\le2j+4$. The smaller sum is listed first. These restrictions follow from the [two diagonal strings](twin.md#2-two-diagonal-strings). That pair cannot have $m=0$.

Each of the following bounds has the form $\sum P(m)\ge T$, over the $h$ column pairs. For $4\mid p$ the [quarter-turn estimate](quarter.md#2-a-contribution-from-each-column-pair) gives

```math
P(m)=12m+4\min(2m,p)+4\min(4m,p),\qquad
T=3(p^2/2-1-4(2j+4)p).
```

If $h$ is odd then $3\nmid p$ in these cases. At least one of the following rows holds by the [parity count](reverse.md#2-lower-bounds-in-the-strips).

```math
\begin{array}{c|c}
P(m)&T\\ \hline
\min(2m,p)&\lceil p^2/9-1-(2j+5)p\rceil\\
m&\lceil(p^2-4-2(6j+19)p)/16\rceil
\end{array}
```

For each row put $\gamma=\min_{1\le m\le s}J(m)/P(m)$. The total of $R$ over the strip is at least

```math
\max\left(\lceil\gamma T\rceil,\ J_*+\lceil\gamma\max(0,T-P(s))\rceil\right).
```

Indeed the first quantity uses all pairs together, and the second sets the special pair aside. Take the smaller answer when there are two rows. Denote the resulting integer by $D_{j,\lambda}$. Since deleting rows gives $W_j\ge W-8pjs_j$, the expression to use for the inner sum of (2) is

```math
\sum_{b\bmod p} S_j(|F_j(b)|)
\ge\max_{\lambda}\left(D_{j,\lambda}+\lambda(\ell-8pjs_j)\right).
\qquad (3)
```

## 4. Reproduction

The first program partitions all integers from $0$ through $pq^2$ into intervals of width $\lceil(pq^2+1)/8192\rceil$, shortening the last one. Subtract $3Q^2$ times the rounded upper bound (1) from the lower bound in (2)–(3). Here are the minima over the intervals.

| $k$ | Minimum difference |
|---:|---:|
| 207 | 10,652,860,227,792,084 |
| 211 | 17,803,504,076,943,874 |
| 213 | 2,153,308,765,255,983 |
| 217 | 9,096,259,477,797,832 |
| 225 | 27,415,501,716,112,214 |
| 231 | 74,938,135,555,459,955 |
| 235 | 90,757,166,558,967,754 |
| 241 | 82,135,778,112,925,622 |

The second program fixes sites instead of steps, enumerates the two error counts separately and uses fractions. It compares all eleven pairs of lower bounds, every interval upper bound and the final minimum for each length.

~~~sh
python3 pruebas/profile_bound.py
python3 pruebas/profile_audit.py
~~~

Every difference is positive. This contradicts the existence of the assumed string.
