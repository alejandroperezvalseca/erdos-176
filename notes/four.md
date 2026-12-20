# An upper bound of $k^2+(k-1)/2$ by counting pairs

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Four/Bound.lean)

**Theorem.** For every odd $k\ge3$,

```math
\boxed{N(k,2)\le k^2+\frac{k-1}{2}.}
```

The proof for $k\ge33$ is elementary. The [Lean theorem through 31](../formal/Erdos176/Goss/Initial.lean) supplies the remaining cases. For even $k$, [periodicity already gives the stronger bound](../formal/Erdos176/Goss/Reduction.lean) $k(k-1)+1$.

The [conjecture of M. J. Goss, Jr.](https://zenodo.org/records/21430486) asks for $k^2$ itself. This estimate improves the [block bound](linear.md) and preserves its sharp leading coefficient. Together with [the lower examples](../RESULTS.md#the-counterexample), it gives

```math
\limsup_{k\to\infty}\frac{N(k,2)}{k^2}=1,\qquad
\lim_{\substack{p\to\infty\\p\ {\rm prime}}}\frac{N(p,2)}{p^2}=1.
```

The [subsequent stability theorem](stability.md) reduces the error term to $O(\sqrt k)$ and removes it for a set of odd lengths of relative density one.

## 1. The four signs

Write $k=2m+1\ge33$, $h=m+1$, $p=k+1=2h$, $q=k-1$ and $N=k^2+m$. Suppose $f(0),\ldots,f(N-1)$ are signs and every valid $k$-term progression with positive step has sum of absolute value at most one.

Consider the first two and last two signs of a $(k+2)$-term progression,

```math
x=f(a),\quad y=f(a+d),\quad z=f(a+kd),\quad w=f(a+pd).
```

The first and last $k$-term sums differ by $x+y-z-w$, so its absolute value is at most two. In particular $x=y=-z=-w$ is impossible. Equivalently $(x+y)(z+w)\ge0$. With brackets denoting indicators, this says

```math
[x\ne w]+[y\ne z]\le [x=z]+[y=w]. \qquad (1)
```

## 2. Summing and accounting for the ends

For $`s\in\{q,k,p\}`$ let $O_s$ and $E_s$ count unordered pairs of opposite and equal signs, respectively, in the same residue class modulo $s$. These are exactly the pairs $a,a+sd$ with $1\le d\le p$ that fit in the string, since $q(p+1)\ge N$.

For $s=q,k$ let $B_s$ count the equal pairs $a,a+sd$ with $0\le a<d$. We claim

```math
O_p+O_q+B_q+B_k\le 2E_k+p(p+1). \qquad (2)
```

Fix $d$ and sum (1) over $0\le a<N-pd$. All opposite pairs at distance $pd$ are included. For distance $qd$, the starts included are those $b$ with $d\le b<N-kd$. The missing starts are in the first $d$ or last $d$ possible positions. The number of missing opposite pairs is at most $2d$ minus the number of equal pairs at distance $qd$ starting before $d$. This remains valid if the two ends overlap or there are fewer than $d$ starts.

On the right, each equal pair at distance $kd$ occurs at most twice. If its start is less than $d$ it occurs at most once. Summing over $d$ now gives (2).

The correction at the ends is substantial. For $s=q$ or $k$ and $0\le a<m$, the progression $a,a+s,\ldots,a+(k-1)s$ fits. At least $m$ signs agree with $f(a)$. Dropping its first $a+1$ positions leaves at least $m-1-a$ equal pairs counted by $B_s$, since their step indices satisfy $d>a$. Consequently

```math
B_q+B_k\ge 2\sum_{a=0}^{m-1}(m-1-a)=m(m-1). \qquad (3)
```

## 3. Counting pairs in the three partitions

A list of $L$ signs with sum $T$ contains $(L^2-T^2)/4$ opposite pairs and $(L^2-2L+T^2)/4$ equal pairs. The residue classes here have the following sizes and absolute sum bounds.

| Modulus | Number of classes | Size | Absolute sum at most |
|---|---:|---:|---:|
| $q$ | $h$ | $k+2$ | 3 |
| $q$ | $m-1$ | $k+1$ | 2 |
| $k$ | $m$ | $k+1$ | 2 |
| $k$ | $h$ | $k$ | 1 |
| $p$ | $h$ | $k$ | 1 |
| $p$ | $h$ | $k-1$ | 4 |

For the first four rows, use $N=q(k+1)+h=k^2+m$ and delete up to two signs to get a $k$-term progression. For the last two, use $N=p(k-1)+h$. Each short class modulo $p$ is paired with the long class whose residue is $h$ smaller. The two interlace to make $2k-1$ terms of step $h$. The first and last $k$-term sums have absolute value at most one and overlap in a single sign. The combined sum therefore has absolute value at most three. Subtracting the long class gives the bound four for the short one. This is where the extra $m$ positions are used.

Substituting in the pair counts yields

```math
\begin{aligned}
4O_q&\ge h((k+2)^2-9)+(m-1)((k+1)^2-4)=k^3+2k^2-5k+2,\\
4E_k&\le m(k^2+3)+h(k-1)^2=k^3-k^2+k-1,\\
4O_p&\ge h(k^2-1)+h((k-1)^2-16)=k^3-9k-8.
\end{aligned}
```

Hence $O_p+O_q-2E_k\ge k^2-4k-1$. Combining this with (2) and (3) gives

```math
m(m-1)\le p(p+1)-(k^2-4k-1)=7k+3,
```

or $k^2-32k-9\le0$. But $k(k-32)\ge33$ for $k\ge33$. This contradiction proves the theorem.

## 4. Formal verification

The [local inequality](../formal/Erdos176/Four/Base.lean), [summation](../formal/Erdos176/Four/Sum.lean) and [boundary correction](../formal/Erdos176/Four/Border.lean) use doubled indicators to keep all expressions integral. The [column counts](../formal/Erdos176/Four/Columns.lean) and [two possible lengths](../formal/Erdos176/Four/Lengths.lean) are combined with the [interlacing lemma](../formal/Erdos176/Four/Interlace.lean) in the [large odd case](../formal/Erdos176/Four/Large.lean).

The formal theorem **finite_large** uses only propext, Classical.choice and Quot.sound. The theorem **all_lengths** combines it with the even case and the finite checks through 31, which use Lean's native compiler. Both are in [Bound.lean](../formal/Erdos176/Four/Bound.lean).
