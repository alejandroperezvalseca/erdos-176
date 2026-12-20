# Centering the signs in nested strips

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Center/Bound.lean) · [Indexing checks](../pruebas/center.py)

**Theorem.** [Goss's conjecture](https://zenodo.org/records/21430486) holds for every $k\ge1940$. In particular the [periodic construction](../RESULTS.md#the-counterexample) gives

```math
N(2^m-1,2)=(2^m-1)^2\qquad (m\ge11).
```

An avoiding word must contain many pairs of opposite signs in the same column modulo $k+1$. We count these pairs at one end of a progression, carry the count a few positions into the progression, and use the fact that the resulting tests have small pairwise inner products.

The [interior-row proof](interior.md) improves the Lean thresholds by applying the first grid test inside each strip. The original argument below still gives an independent proof from 1940.

## 1. The input from the cycle

Fix an odd $k\ge1940$. Write $p=k+1$, $q=k-1$, $n=k^2$. Suppose $f$ is a string of $n$ signs, indexed from zero, in which every $k$-term arithmetic progression with nonzero step sums to $\pm1$. Let $B$ be the sum of squares of all $p$-term progression sums with positive step. The [stability estimate](stability.md) gives, with $L=19$,

```math
57B\le k^2(5472+3q). \qquad (1)
```

For $0\le j\le21$ delete $j$ rows at each end of the rectangle of $pq=n-1$ signs. Write

```math
A_j=[jp,(q-j)p)\cap\mathbb Z,\quad s_j=q-2j,\quad
F_j(b)=\sum_{\substack{x\in A_j\\x\equiv b\pmod p}} f(x),\qquad
W_j=\sum_{b=0}^{p-1}(s_j^2-F_j(b)^2).
```

Each summand in $W_j$ is four times the number of unordered opposite pairs in that column of $A_j$. Deleting two rows removes at most $2pq$ pairs. We use

```math
8W_0\ge(k-242)k^2,\qquad W_j\ge W_0-8jk^2. \qquad (2)
```

Here is the [first inequality](../formal/Erdos176/Center/Cost.lean) in detail. If $3\mid p$ the [odd-divisor theorem](stability.md) already excludes the word. Otherwise, in the notation of the [truncated count](cap.md), its even and odd half-period cases give at least one of

```math
k^2-240k-25\le6U,\qquad k^2-125k-18\le16D.
```

The same column estimates, before comparing with $B$, give $(3k-5)U\le4W_0$ and $2qD\le W_0+4p$. Hence either $24W_0\ge(3k-5)(k^2-240k-25)$ or $8W_0\ge q(k^2-125k-18)-32p$. Both imply (2).

## 2. Reading a progression from inside

Use the directed set $\Omega$ of pairs $(a,d)$ with $d\ne0$ and $0\le a,a+kd<n$. Set $Z(a,d)=\sum_{t=0}^k f(a+td)$. All inner products below are sums over $\Omega$. Each progression occurs twice, so $`\|Z\|^2=2B`$.

For $x=ck+u$, $0\le u<k$, put $D_x=[-c,k-1-c]\cap\mathbb Z$ and $D_x^*=D_x\setminus\{0\}$. These are exactly the steps for which $x+kd$ lies in the square, with zero included or excluded respectively. For $x\in A_j$ set

```math
R_i(x)=\sum_{d\in D_x^*} Z(x-id,d)\qquad(0\le i\le j).
```

For $d\in D_x$ and $0\le i\le j$, the point $y=x-(j-i)d$ belongs to $A_i$, since $|d|<k$. Also $d\in D_y$ since $y+kd$ lies between $x$ and $x+kd$. In particular all these windows fit.

For any nonzero integer $t$ with $-j\le t\le k$, the $k$ points $x+td$ as $d$ runs over $D_x$ form an allowed progression. Thus

```math
|R_j(x)-R_0(x)|\le2j. \qquad (3)
```

Indeed $R_i-R_{i+1}$ sums $f(x+(k-i)d)-f(x-(i+1)d)$ over $D_x^*$. The omitted zero term cancels, leaving the difference of two sums of absolute value one. See the [row geometry](../formal/Erdos176/Center/Rows.lean) and [telescoping argument](../formal/Erdos176/Center/Moving.lean).

## 3. A lower bound in one column

Fix $j$ and one column $b$ in $A_j$. Write $s=s_j$, $F=F_j(b)$, $t=|F|$. For each of its positions $x$ let

```math
G_j(x)=s f(x)-F,\qquad M_j(x)=s-f(x)F=|G_j(x)|,\qquad T_x=f(x)R_0(x).
```

We have $\sum_x G_j(x)=0$, $\sum_x M_j(x)=s^2-F^2$ and $\sum_x G_j(x)^2=s(s^2-F^2)$ in this column.

Let $P(x,d)=f(x)Z(x,d)$ on $D_x^*$ and $P(x,0)=0$. Deleting the first sign shows $P(x,d)\in\{0,2\}$, so $T_x=\sum_{d\in D_x}P(x,d)\ge0$. For $y=x+pd$ in the same column,

```math
P(x,d)+P(y,-d)\ge1-f(x)f(y).
```

For opposite signs this is equality by cancellation of the interior terms. Summing over ordered pairs gives $2\sum_x T_x\ge s^2-F^2$.

We also have a bound at a [single position](../formal/Erdos176/Center/Neighbor.lean),

```math
T_x\ge s-p-f(x)F. \qquad (4)
```

For each $y=x+pd$ in the column, $P(x,d)\ge f(x)f(x+d)-f(x)f(y)$. For $d\ne0$ this follows by bounding the sum from $x+2d$ to $y$ below by $-1$ after multiplication by $f(x)$. For $d=0$ both sides vanish. For the other $k-s$ steps use $P(x,d)\ge f(x)f(x+d)-1$. Summing gives (4), since $\sum_{d\in D_x}f(x+d)=\pm1$.

Write $M_j(x)=(s-t)+(t-f(x)F)$. The second term is zero or $2t$, and in the latter case (4) gives $T_x\ge s-p+t$. Hence

```math
\begin{aligned}
\sum_x M_j(x)T_x
&\ge (s-t)(s^2-t^2)/2+t(s-t)(s-p+t)\\
&=(s-t)((s+t)^2-2pt)/2\\
&\ge (\sqrt{2ps}-p)(s^2-t^2).
\end{aligned}
```

The last step is the square inequality $(s+t-\sqrt{2ps})^2\ge0$. For $k\ge1940$ and $j\le21$,

```math
(8p+3k+16j)^2\le(11k+344)^2\le128p(k-43)\le128ps.
```

Using (3) and $G_j(x)=f(x)M_j(x)$ therefore gives

```math
8\sum_x G_j(x)R_j(x)\ge3k(s^2-F^2). \qquad (5)
```

## 4. Cross terms

At $(a,d)\in\Omega$ let $U_j(a,d)=G_j(x)$ if $x=a+jd\in A_j$ and $d\in D_x^*$. Set it to zero otherwise. The [change of variables](../formal/Erdos176/Center/Lift.lean) between these progressions and the pairs $(x,d)$ gives

```math
8\langle U_j,Z\rangle\ge3kW_j,\qquad
\|U_j\|^2=q s_j W_j.
```

For $0\le i<j$ we claim $\langle U_j,U_i\rangle\le s_i W_j$. Put $r=j-i$. By the nesting in Section 2, the sum is

```math
\sum_{x\in A_j}G_j(x)\sum_{d\in D_x^*}
\left(s_i f(x-rd)-F_i(x-rd\bmod p)\right).
```

The $f$ part contributes at most zero for each $x$. Including $d=0$ gives a sum of $k$ signs equal to $\pm1$ and removing it subtracts $f(x)$, which has the sign of $G_j(x)$ whenever the latter is nonzero.

For the other part complete $D_x^*$ to a full period by adding $0$ and $k-c$. The sum over that period depends only on $x\bmod p$, even if $r$ and $p$ have a common factor. It therefore cancels against the column sum of $G_j$. The term for $0$ also cancels. The remaining term has size at most $s_i|G_j(x)|$, proving the [claim](../formal/Erdos176/Center/Periodic.lean).

## 5. Contradiction

Put $U=\sum_{j=0}^{21} U_j$ and $W=\sum_{j=0}^{21} W_j$. The cross terms give

```math
\|U\|^2\le\sum_{j=0}^{21}(qs_j+2jq)W_j=q^2W,\qquad
8\langle U,Z\rangle\ge3kW.
```

Expanding $`\|8kZ-3U\|^2\ge0`$ and using $q^2\le k^2$ gives $128B\ge9W$. By (2),

```math
1024B\ge9\left(22(k-242)-64\cdot231\right)k^2.
```

Combined with (1), this forces $(8214k-15915660)k^2\le0$. The coefficient is already $19500$ at $k=1940$ and is strictly increasing. This contradiction proves the theorem for odd $k$. The [even case](goss.md#even-lengths) finishes the proof.

The Lean proofs of the [squared norm bound](../formal/Erdos176/Center/Project.lean) and the [numerical comparison](../formal/Erdos176/Center/Bound.lean) use only integer arithmetic.
