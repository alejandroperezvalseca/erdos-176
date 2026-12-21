# The linear term along the primes

Alejandro Perez-Valseca · 21 December 2026 · [Square bound](universal.md) · [Finite theorem in Lean](../formal/Erdos176/Linear/Bound.lean) · [Computational checks](../pruebas/transition.py)

The [universal square bound](universal.md) and the [prime lower bound](../formal/Erdos176/PrimeLower.lean) leave a gap of $p-2$ at an odd prime $p$. Here we determine the linear term for a set of primes of relative density one. The argument works with two systems of residue classes, modulo $k$ and modulo $k+1$.

**Theorem.** Let $H\ge 10000$ be an integer. Suppose $k$ is odd, $k\ge H^{100}$ and $k+1$ has an odd divisor $r$ with $3\le r\le H$. Then

```math
N(k,2)\le k(k-1)+\left\lceil k/H\right\rceil .
\qquad (1)
```

**Consequence.** On a set of primes of relative density one,

```math
N(p,2)=p^2-p+O(p^{99/100}).
\qquad (2)
```

Thus $(p^2-N(p,2))/p$ tends to one along that set. An [elementary count](sieve.md) bounds the number of exceptions up to $X$ by $O(X/(\log X)^2)$. We do not obtain the constant term in the [proposed exact value](https://www.erdosproblems.com/forum/thread/176#post-8414). The hypothesis in (1) excludes $k=2^m-1$, where the square bound is attained. The large exponent in the size condition keeps the estimates elementary. This argument gives no practical numerical cutoff for small primes.

## 1. Two kinds of columns

Use $p=k+1=2h$, $q=k-1$, $n=kq$ for the proof, reserving $p$ for a prime only in the conclusion. Let $1\le m\le k$ with $mH\ge k$. Suppose the signs $f(x)$ on $0\le x < n+m$ avoid discrepancy two on every $k$-term progression. Extend them arbitrarily by signs to all nonnegative indices. Write

```math
G_t=\sum_{c=0}^{k-1}f(t+ck)\quad(0\le t < k),
\qquad V_b=\sum_{c=0}^{k-1}f(b+cp)\quad(0\le b < p).
```

The $kp$ sites $0\le x < kp$ correspond bijectively to the pairs $(t,b)=(x\bmod k,x\bmod p)$, since $k$ and $p$ are coprime. A site in row $c$ of column $t$ has $b=t-c\bmod p$.

Call a column $t$ **mixed** if $H^{12}(k-|G_t|)\ge k$, and call it **pure** otherwise. Denote the two sets by $R$ and $P$ and their sizes by $B$ and $A$, respectively. All $0\le t < m$ belong to $R$, as their $k$ signs at step $k$ sum to a sign. In particular $B\ge m\ge k/H$.

We show that on the $kp$ sites the following rule makes at most $500k^2/H^{12}$ mistakes. On $P$ predict a sign $\sigma_t$ depending only on $t$. On $R$ predict a sign $w_b$ depending only on $b$. We then show that these two rules cannot coexist in the required proportions.

### A counting fact

For $s=k$ or $s=p$, put $C_v=\sum_{i=0}^{k-1}f(v+is)$ for $0\le v < s$. For any factorization $s=ug$ with $u\ge2$,

```math
\left|\sum_{i=0}^{u-1} C_{z+ig}\right|\le 5u
\qquad (0\le z < g).
\qquad (3)
```

The interlaced progression of step $g$ contains $ku$ terms. Its first $(k-2)u$ terms fit in $[0,n)$ because $(k-2)s\le n$. Split them into $u$ blocks of length $k-2$. Each extends within this interval by two terms at one end and has sum of magnitude at most three. The $2u$ remaining terms cost at most $2u$.

Consequently, for every $0 < j < s$, with subscripts taken modulo $s$,

```math
\left|\sum_{d\bmod s} C_{x+jd}\right|\le5s.
\qquad (4)
```

Indeed $g=\gcd(s,j)$, and each member of the relevant class occurs $g$ times.

## 2. A weighted sum over progressions

We use the [endpoint argument](stability.md) on the full square with the last row removed from the sums of signs. Write

```math
\begin{aligned}
\Omega&=\{(a,d):1\le d < k,\ 0\le a < k^2-kd\},\\
S(a,d)&=\sum_{i=0}^{k-1}f(a+id),\\
Z(a,d)&=\begin{cases}
\sum_{i=0}^{k}f(a+id)&a+kd < n,\\
0&\text{otherwise},
\end{cases}\\
e(x)&=kf(x)-G_{x\bmod k}.
\end{aligned}
```

Use the sum of products on $\Omega$ as inner product. For any function $v$ on the sites let $v_i(a,d)=v(a+id)$. Put $B_i=\langle Z,e_i+e_{k-i}\rangle$. We claim that

```math
0\le B_0\le 100k^4/H^{25}.
\qquad (5)
```

For the lower bound, a nonzero $Z$ is twice the common sign at the two endpoints, since deleting either gives a sign. Both endpoints belong to the same column modulo $k$. Each contribution is nonnegative.

For the upper bound define

```math
T_{ij}(v,e)=\langle v_i,e_j\rangle+\langle v_{k-i},e_{k-j}\rangle .
```

For $1\le j\le k$ we have

```math
|T_{0j}(f,e)|\le12k^3,\qquad
|T_{0j}(e,e)|\le24k^4 .
\qquad (6)
```

To see this, group both orientations by their first endpoint $x=ck+t$. The factor multiplying $v(x)$ is

```math
\sum_{i=0}^{k-1}e(x+(i-c)j)-e(x).
```

At $j=k$ the sum is zero by centering. At $j < k$ and $c < q$ the first $q$ sites lie in $[0,n)$. The $q$-term progression extends by one term at one end, since $(q+1)j\le n$. These $q$ signs therefore sum to at most two in magnitude. Including the last sign costs one. The periodic part of the sum is bounded by $5k$ by (4), and $|e(x)|\le 2k$. This gives $10k$ for the whole factor. On the last row use $2k^2$. Summing gives (6).

To compare two adjacent slots, let $S^*(a,d)$ equal $S(a,d)$ when $a+qd < n$ and zero otherwise. On the progressions with $a+kd < n$,

```math
Z(e_{i+1}-e_i)=f_0 e_{i+1}-f_k e_i+
S^*(a+d,d)e_{i+1}-S^*(a,d)e_i.
```

On the other progressions the error is at most $8k$ each, and there are at most $k^2$ of them. The last two products telescope with a shift of $d$ in $a$, costing at most $4k\sum_{d=1}^{k-1}d\le2k^3$. Subtract the same comparison at $k-i-1$. The first two products give $T_{0,i+1}(f,e)-T_{0,k-i}(f,e)$. Hence $|B_{i+1}-B_i|\le50k^3$.

Set $M=H^{25}$, $L=M^2$ and $U=\sum_{i=0}^{L-1}(e_i+e_{k-i})$. We have

```math
LB_0-50L^2 k^3\le \langle Z,U\rangle,\qquad
\|U\|^2\le 8Lk^5+64L^3 k^4\le 72L k^5 .
```

For the second inequality expand the norm as the sum of $T_{ij}(e,e)+T_{i,k-j}(e,e)$ for $0\le i,j < L$. Shifting both indices by one costs at most $8k^4$, by the same telescoping with products bounded by $4k^2$. By symmetry and reflection every off-diagonal term can be reduced to (6) in at most $L$ shifts. It is at most $32Lk^4$. Only the $L$ terms $T_{ii}$ are diagonal, each bounded by $8k^5$. Here $L^2\le k$.

Since $`\|Z\|^2\le4k^3`$, expanding $`\|4MkZ-U\|^2\ge0`$ gives $\langle Z,U\rangle\le17Mk^4$. The two estimates imply $M B_0\le 17k^4+50 M^3 k^3\le 100k^4$, proving (5).

## 3. Recovering a sign in each residue

Put $`D_Z=\sum_{(a,d)\in\Omega,\ a\bmod k\in R}|Z(a,d)|`$. At a mixed column, each nonzero contribution to $B_0$ is at least $2k|Z|/H^{12}$, so (5) gives

```math
D_Z\le 50k^3/H^{13}.
\qquad (7)
```

On a pure column take $\sigma_t$ to be the majority among its $k$ sites in the square. There are fewer than $k/(2H^{12})$ errors per column there and at most one more per column in $[0,kp)$.

For each $b$ take $w_b$ to be a majority among the $B$ sites in $[0,kp)$ that are in $R$ modulo $k$ and in column $b$ modulo $p$. Break ties arbitrarily.

For two such sites $x < y < n$ in this column, write $y=x+pd$. Then

```math
f(y)-f(x)=Z(x+d,d)-Z(x,d).
```

Both terms occur in (7) since $x+d\equiv y\bmod k$. A given progression appears at most once in each role, so there are at most $D_Z$ unordered pairs with opposite signs in the mixed parts up to $n$. The omitted sites lie in the last two rows of the array of width $p$. Each column therefore adds at most $2B$ pairs. Each minority site has at least $B/2$ majority partners. The total number $D$ of errors in the prediction of Section 1 satisfies

```math
D\le \frac{k^2}{2H^{12}}+k+4p+\frac{2D_Z}{B}
\le \frac{500k^2}{H^{12}}.
\qquad (8)
```

The odd divisor $r$ forces a substantial pure part. Predicting $w_b$ on **all** the sites would cost at most $D+pA$ errors. In each class of columns modulo $p/r$ the predicted sum has magnitude at least $k$, since the class has $r$ columns. Its actual sum has magnitude at most $5r$ by (3). Thus $2(D+pA)\ge(p/r)(k-5r)$. It follows that

```math
A\ge k/(4H),\qquad B\ge m\ge k/H .
\qquad (9)
```

### The two estimates on the word $w$

Let $D_b$ count errors in column $b$ modulo $p$ on $[0,kp)$ and put $G=\sum_{t\in P}\sigma_t$. The bijection of Section 1 gives

```math
|V_b-G-Bw_b|\le 2D_b.
```

Write $W=\sum_b w_b$. For each of the $m$ complete columns at step $k$ the first $k$ predicted signs sum to $W$ minus a single sign. Thus $|W|\le 2+2D/m$. Summing the estimate for $V_b$ and applying (3) with $g=1$ gives $p|G|\le5p+2D+B|W|$.

Put $`U_0=\#\{b:w_b=w_{b+h}\}`$. By (3) with $u=2$, $|V_b+V_{b+h}|\le10$. Consequently

```math
2B U_0\le 10p+2p|G|+4D,\qquad
U_0\le 10000k/H^{11}.
\qquad (10)
```

For $0 < j < p$ put $C_j=\sum_{x,d\bmod p} w_x w_{x+jd}$. By (4), for each $x$ the sum of the $V_{x+jd}$ over $d$ has magnitude at most $5p$. The total error over $x,d$ is at most $2pD$. Hence

```math
B C_j\le5p^2+p^2|G|+2pD,\qquad
C_j\le10000k^2/H^{11}.
\qquad (11)
```

For both numerical estimates substitute $p|G|\le5p+2D+B|W|$ before dividing by $B$, then use (8) and (9).

## 4. Counting transitions between the two kinds of columns

Work modulo $k$ in this section. Put

```math
\mathcal Q=\{(y,d):y\in P,\ 1\le d\le q/2,\ y-d\in R,\ y+d\in R\}.
```

We claim

```math
Q:=|\mathcal Q|\ge k^2/(128 H^4).
\qquad (12)
```

For $0\le z < m$ let $T_z$ be the number of $y\in P$ with $2y-z\in R$. Put $T=\sum_{z < m} T_z$. Since $z\in R$ and $k$ is odd, $y-z$ is congruent to exactly one of $\pm d$ for some $1\le d\le q/2$. Thus $T\le2Q$.

As doubling is bijective, the symmetric difference between $2P-z$ and $P$ has size $2T_z$. Put $D_P(j)=|P\mathbin{\triangle}(P+j)|$. For $0\le j\le m/2$ and $0\le z < m-j$ we have

```math
D_P(j)\le 2T_z+2T_{z+j}
```

by comparing $P$ and $P+j$ through $2P-z$. Summation gives $D_P(j)\le8T/m$. Every residue modulo $k$ is a sum of at most $4H$ integers between zero and $\lfloor m/2\rfloor$, since $mH\ge k$ and $m\ge 3$. The triangle inequality now gives $D_P(j)\le32HT/m$ for every $j$. Sum over $j$ to obtain $2AB\le32kHT/m$. This proves (12) by (9).

## 5. Each transition forces an approximate period

For $d$ modulo $p$ put $`\delta(d)=\#\{b:w_{b-d}\ne w_b\}`$. We claim

```math
\sum_{(y,d)\in\mathcal Q}\delta(d)
\le 100000 k^3/H^{11}.
\qquad (13)
```

Fix $(y,d)\in\mathcal Q$ with $0\le y < k$. For $1\le c\le h-3$ put $z=ck+y$ and $b=z\bmod p$. All sites from $z-d$ to $z+pd$ lie in $[0,n)$, since $d\le h-1$. Consider the two sums $Z(z-d,d)$ and $Z(z+d,d)$. Their first sites are both mixed. If they vanish, then

```math
S(z,d)=-f(z-d),\qquad S(z+d,d)=-f(z+pd).
```

But $S(z+d,d)-S(z,d)=f(z+kd)-f(z)$. The two sites on the right are in the same pure column $y$. If the four predictions at $z-d,z,z+kd,z+pd$ are correct, it follows that $w_{b-d}=w_b$.

For a fixed $d$ each of the four site maps from $(y,c)$ is injective. For each of the two sums the map from $(y,d,c)$ to the progression is injective as well. Thus there are at most $2D_Z+4kD$ failures in these comparisons. For a fixed $(y,d)$ the tested residues $b=y-c$ form an interval of $h-3$ consecutive residues. Translating this interval by $h$ gives the same comparisons except for at most $2U_0$ errors by (10). The two intervals are disjoint and leave just six positions. Therefore

```math
\sum_{(y,d)\in\mathcal Q}\delta(d)
\le4D_Z+8kD+(6+2U_0)Q.
```

Now use (7), (8), (10) and $Q\le k^2$ to obtain (13).

## 6. The second moment rules out so many approximate periods

Take $J=1024H^4 < p$ and set $L_d=\sum_{x\bmod p}(\sum_{i=0}^{J-1}w_{x+id})^2$. Expanding and using (11) gives

```math
\sum_{d\bmod p}L_d\le Jp^2+10000 J^2 k^2/H^{11}.
```

On the other hand, $\delta(id)\le i\delta(d)$ by the triangle inequality. Hence

```math
L_d=J^2p-4\sum_{0\le i < j < J}\delta((j-i)d)
\ge J^2p-4J^3\delta(d).
```

In $\mathcal Q$ each $d$ occurs at most $k$ times. Since $L_d\ge0$, (12) and (13) imply

```math
\frac{J^2 k^3}{128H^4}
\le k(Jp^2+10000J^2 k^2/H^{11})+400000 J^3 k^3/H^{11}.
```

Divide by $J^2 k^3/H^4$, use $p\le 2k$ and substitute $J$. We get

```math
\frac1{128}\le\frac4{1024}+\frac{10000}{H^7}+
\frac{409600000}{H^3} < \frac1{128},
```

a contradiction. This proves (1).

## 7. A set of primes of relative density one

Now let $p$ denote an odd prime. Put $H=\lfloor p^{1/100}\rfloor$. For $H\ge10000$, if $p+1$ has an odd divisor between 3 and $H$, (1) and the [prime construction](../formal/Erdos176/PrimeLower.lean) give

```math
p(p-1)+2\le N(p,2)\le p(p-1)+\lceil p/H\rceil .
```

For example this applies to every sufficiently large prime congruent to $2$ modulo $3$. To see why it applies on a set of relative density one, fix any finite set $F$ of odd primes. By the [prime number theorem in arithmetic progressions](https://abel.math.harvard.edu/~elkies/M229.26/index.html) for the fixed modulus $\prod_{\ell\in F}\ell$, the proportion of primes $p$ for which no $\ell\in F$ divides $p+1$ tends to

```math
\prod_{\ell\in F}\left(1-\frac1{\ell-1}\right).
```

For large enough $p$ every $\ell\in F$ is at most $H$. Thus this product bounds the upper relative density of the exceptions. It can be made arbitrarily small by the [divergence of the sum of reciprocal primes](https://people.math.harvard.edu/~elkies/M259.06/euler.pdf). Since $p/H\le 2p^{99/100}$ for large $p$, this proves (2).

## 8. Formal verification

[Lean 4](../formal/Erdos176/Linear/Bound.lean) proves (1), including its form for every $m\le k$ with $mH\ge k$, and the two-sided bound for a prime with the specified divisor. The [axiom check](../formal/CheckLinear.lean) repeats the forcing statement with signs, a positive step and a finite interval. It accepts only `propext`, `Classical.choice` and `Quot.sound`. Section 7 gives a short proof of relative density using the two cited theorems. A separate [elementary count of exceptions](sieve.md) gives a [Lean proof of (2)](../formal/Erdos176/Sieve/Primes.lean) with the same three axioms.

| Part | Lean source |
| --- | --- |
| Interlaced columns and cyclic sums | [Blocks](../formal/Erdos176/Linear/Blocks.lean), [Cosets](../formal/Erdos176/Linear/Cosets.lean) |
| The centered sum and (5) | [Drift](../formal/Erdos176/Linear/Drift.lean), [Matrix](../formal/Erdos176/Linear/Matrix.lean), [Energy](../formal/Erdos176/Linear/Energy.lean) |
| The two types of column and (7)–(8) | [Mixed](../formal/Erdos176/Linear/Mixed.lean), [Recovery](../formal/Erdos176/Linear/Recovery.lean), [Prediction](../formal/Erdos176/Linear/Prediction.lean) |
| The divisor and estimates (9)–(11) | [Odd](../formal/Erdos176/Linear/Odd.lean), [Model](../formal/Erdos176/Linear/Model.lean) |
| The count (12) | [Doubling](../formal/Erdos176/Linear/Doubling.lean), [Triples](../formal/Erdos176/Linear/Triples.lean), [Many](../formal/Erdos176/Linear/Many.lean) |
| The shift estimate (13) | [Comparison](../formal/Erdos176/Linear/Comparison.lean), [Halves](../formal/Erdos176/Linear/Halves.lean), [Periods](../formal/Erdos176/Linear/Periods.lean) |
| The incompatible moment estimates | [Moment](../formal/Erdos176/Linear/Moment.lean), [Contradiction](../formal/Erdos176/Linear/Contradiction.lean) |

To reproduce from the repository root with the pinned toolchain, run

```sh
python3 pruebas/transition.py
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Erdos176.Linear.Bound
lake lean CheckLinear.lean
```

The Python checks exercise the identities on small words. The Lean proof quantifies over every admissible length and sign assignment independently of these tests.
