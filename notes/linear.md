# An asymptotically sharp bound for discrepancy two

Alejandro Perez-Valseca · 20 December 2026 · [Algebra and indexing checks](../pruebas/linear.py)

**Theorem.** For every integer $k\ge2$,

```math
\boxed{N(k,2)\le k^2+3k.}
```

Here $N(k,2)$ is the least length forcing a sum of absolute value at least two on a $k$-term arithmetic progression with positive step, for every string of signs. The argument below proves the bound for all odd $k\ge101$. The [integer certificates](goss.md) give the stronger bound $k^2$ for all odd $k\le171$. For even $k$, consecutive windows of sum zero force period $k$, contradicting the progression with step $k$ at length $k(k-1)+1$.

The [periodic construction](../RESULTS.md#the-counterexample) gives $N(k,2)\ge k^2$ when $k=2^m-1$, $m\ge2$. The [prime lower bound](../formal/Erdos176/PrimeLower.lean) gives $N(p,2)\ge p(p-1)+2$ for every odd prime $p$. Consequently

```math
\limsup_{k\to\infty}\frac{N(k,2)}{k^2}=1,\qquad
\lim_{\substack{p\to\infty\\p\ {\rm prime}}}\frac{N(p,2)}{p^2}=1.
```

[M. J. Goss, Jr.](https://zenodo.org/records/21430486) conjectures the exact bound $k^2$. The [subsequent pair-counting proof](four.md) reduces the gap from $3k$ to $(k-1)/2$ for odd $k$.

## 1. Counting one correlation in two ways

Fix odd $k\ge101$. Let $N=k^2+3k$, $p=k+1$, $m=(k-1)/2$. Suppose a signing $f$ of positions $0,\ldots,N-1$ avoids discrepancy two. Every valid sum

```math
S(a,d)=\sum_{j=0}^{k-1}f(a+jd),\qquad d\ge1,
```

is then $1$ or $-1$. Consider

```math
E=\sum_{i=0}^{k-1}\sum_{b=0}^{4k-1}\sum_{d=1}^k
f(ki+b)\,S((k-d)i+b,d). \qquad (1)
```

In each product the first sign occupies slot $i$ of the progression. All terms fit, since its last position is $ki+b+(k-1-i)d\le(k-1)k+4k-1$.

We first split the $4k$ offsets $b$ into four blocks of length $k$. Each block gives a large lower bound because the progressions of step $p$ are balanced. For an upper bound we keep the start and the step fixed instead. The possible slots form a short string, and correlations at its first four distances can be estimated separately.

## 2. Lower bound from step $k+1$

Fix $`A\in\{0,k,2k,3k\}`$ and restrict (1) to $A\le b<A+k$, writing the result as $E_A$. Put

```math
Z(a,r)=\sum_{j=0}^k f(a+jr).
```

We claim the identity

```math
E_A=k^2+\sum_{r=1}^{k-1}\ \sum_{a=A}^{A+k(k-r)-1} Z(a,r)^2. \qquad (2)
```

To see this, expand $S$ in (1). The terms using its slot $i$ contribute $k^3$. For fixed $b$ and slots $i<i+r$, combine the two orders of the pair and sum over $d=1,\ldots,k$. With $a=ki+b$ the result is

```math
f(a)(Z(a,r)-f(a))+f(a+kr)(Z(a,r)-f(a+kr))=Z(a,r)^2-2.
```

Indeed, deleting either endpoint of $Z$ gives a sum whose square is one. Thus $Z f(a)=Z f(a+kr)=Z^2/2$. For fixed $r$, varying $i,b$ gives every start in (2) exactly once. Subtracting $2k\binom{k}{2}$ from $k^3$ leaves $k^2$.

Now count unordered pairs of opposite signs in $[A,A+k^2)$ whose distance is a multiple of $p$. Each such pair has the form $a,a+pr$ with $1\le r\le k-1$. Since

```math
Z(a+r,r)-Z(a,r)=f(a+pr)-f(a),
```

at least one of the two even sums is nonzero and contributes at least four to (2). Both starts occur there. Each square in (2) can be used by at most two pairs. Thus the sum of squares is at least twice the number of opposite pairs.

Modulo $p$, the block has one class of size $k$ and $k$ classes of size $k-1$. The first has sum of absolute value one. Each shorter class can be extended to $k$ terms in the ambient string, since $N\ge kp$ and its terms are consecutive in their residue class. Its sum has absolute value at most two. A list of $s$ signs with sum $t$ has $(s^2-t^2)/4$ opposite pairs. We obtain

```math
E_A\ge k^2+\frac{k^2-1+k((k-1)^2-4)}2
=\frac{k^3+k^2-3k-1}2.
```

Summing the four blocks gives

```math
E\ge 2(k^3+k^2-3k-1). \qquad (3)
```

## 3. A five-term inequality for a string of signs

For signs $z_1,\ldots,z_s$ with $s\ge1$ put $X=\sum_i z_i$ and $C_g=\sum_{i=1}^{s-g}z_i z_{i+g}$, using zero for an empty sum. Let $D$ count sign changes in the first pair and the last pair. Set $D=0$ for $s=1$, and count the same pair twice for $s=2$. Then

```math
10|X|\le4s+8+\sum_{g=1}^4(5-g)C_g-2D. \qquad (4)
```

Extend the string by zeros and take its $s+4$ overlapping windows of length five that meet the string. Their sums $T$ satisfy

```math
\sum T=5X,\qquad \sum T^2=5s+2\sum_{g=1}^4(5-g)C_g.
```

Use $4|T|=T^2+4-(|T|-2)^2$. At least $s$ window sums are odd. For $s\ge4$ there are two windows of each overlap size 1 through 4 and $s-4$ of size 5. For $s=1,2,3$ the odd counts are $5,2,5$. Each of the $D$ changes also gives a distinct window of overlap two with sum zero. Hence the total subtracted is at least $s+4D$. The triangle inequality gives (4).

## 4. Grouping by start and step

Put $t=k-d$. For a fixed $d$ between 1 and $k$, the starts in (1) run from 0 to $4k-1+(k-1)t$. For each start $a$ the slots

```math
I(a,d)=\{0\le i < k:0\le a-ti<4k\}
```

form a nonempty interval of integers. Apply (4) to the string $`z=(f(a+id))_{i\in I(a,d)}`$. Its contribution to (1) is $S(a,d)X\le|X|$. Write $R_g$ for the sum of the $C_g$ over all these strings and $`D_*`$ for the sum of $D$. The total length is $4k^3$ by the original indexing. The number of strings is

```math
P=\sum_{d=1}^k\big(4k+(k-1)(k-d)\big)=4k^2+\frac{k(k-1)^2}{2}.
```

Thus

```math
10E\le16k^3+8P+\sum_{g=1}^4(5-g)R_g-2D_*. \qquad (5)
```

### 4.1. The four correlations

For $1\le g\le4$ we have

```math
R_g\le(k-g)\left[(4-g)k+\frac{g(3k-1)}2\right]. \qquad (6)
```

Indeed, slots $i$ and $i+g$ belong to the same string exactly when $0\le i<k-g$ and $g(k-d)\le b<4k$ for $b=a-ti$. Their product is $f(ki+b)f(ki+b+gd)$. Fix $i$ and split the sum over $b$ at $gk$.

For $gk\le b<4k$ the sum over $d=1,\ldots,k$ is at most one for each $b$, by the progression of step $g$ starting at $ki+b+g$. This gives the first term in brackets.

For $g(k-d)\le b<gk$, the pairs cross the cut $B=k(i+g)$. In each residue class write $u_j=f(B+c-jg)$ and $v_j=f(B+c+(j-1)g)$ for $0\le c<g$, $1\le j\le k$. All indices lie between $ki$ and $B+kg-1\le N-1$. The contribution for this $c$ is

```math
\sum_{j=1}^k u_j\sum_{l=1}^{k+1-j}v_l
=\sum_{j=1}^k u_j\left(S(B+c-(j-1)g,g)-\sum_{l=1}^{j-1}u_l\right)
\le k+\frac{k-(\sum_j u_j)^2}{2}\le\frac{3k-1}{2}.
```

The indexing uses $d=j+l-1$. Summing over the $g$ residues and $k-g$ choices of $i$ gives (6).

### 4.2. Changes at the ends

We claim

```math
D_*\ge(k-2)m(m-1)+2(3k+1)m. \qquad (7)
```

Count first pairs. For $i=0$ and $k-1\le b<4k$, slots 0 and 1 belong to the string for every $d$. Among $f(b+1),\ldots,f(b+k)$ at least $m$ signs differ from $f(b)$. This gives $(3k+1)m$ changes.

For $1\le i\le k-2$ take $b=4k-j$, $1\le j\le m$. For every $1\le d\le k-j$, the first two slots of the string are $i,i+1$. Indeed the offset for the preceding slot is $b+(k-d)\ge4k$ and the next offset is $b-(k-d)\ge0$. At $x=ki+b$ the $k$ consecutive signs starting at $x+1$ fit and include at least $m$ signs opposite to $f(x)$. Dropping the last $j$ leaves at least $m-j$ changes. Summing over $i,j$ adds $(k-2)m(m-1)/2$. Each first pair is counted at most once since its first slot and start determine $b$.

Reversing the full signing sends $i$ to $k-1-i$ and $b$ to $4k-1-b$. It gives the same bound for last pairs, proving (7).

## 5. Contradiction

The sum of the four bounds in (6) with weights $5-g$ is $50k^2-115k+25$. Subtract the upper bound for $10E$ in (5)–(7) from ten times the lower bound (3). The result is

```math
\frac{k^3-102k^2+105k-100}{2}
=\frac{y^3+201y^2+10104y+304}{2},\qquad y=k-101.
```

This is strictly positive for every $k\ge101$. The assumed signing cannot exist.

The [standard-library checks](../pruebas/linear.py) test the indexing, the local string inequality and the polynomial calculation. The argument for $k\ge101$ uses only the identities and inequalities above. For the finite range see the [matrix proof and reproduction steps](goss.md).
