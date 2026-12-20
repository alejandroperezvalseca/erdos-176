# A square-root error term and Goss's conjecture at density one

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Stability/Bound.lean) · [Indexing checks](../pruebas/stability.py)

**Theorem.** For every integer $k\ge2$,

```math
\boxed{N(k,2)\le k^2+\lfloor 5\sqrt{k}\rfloor.}
```

There is a second conclusion. If $k+1$ has an odd divisor $r>1$ with $100r^2\le k$, then

```math
\boxed{N(k,2)\le k^2.}
```

Thus [Goss's conjecture](https://zenodo.org/records/21430486) holds for a set of lengths of natural density one, also of relative density one among odd lengths. For example, the second result covers every odd $k\ge900$ with $k\equiv 2\pmod3$. It leaves the family $k=2^m-1$ untouched. The [periodic examples](../RESULTS.md#the-counterexample) show that this family needs at least $k^2$ positions.

Here $N(k,2)$ is the least length forcing a sum of absolute value at least two on some $k$-term arithmetic progression of positive step, for every string of signs. We use indices starting at zero. The [previous bound](four.md) supplies the small lengths in the first assertion and [periodicity](goss.md#even-lengths) handles all even lengths.

The [large-length theorem](center.md) uses the stability estimate below to prove the conjecture for every $k\ge1940$, including the family $k=2^m-1$.

## 1. Stability on the first square

Fix odd $k\ge3$. Put $n=k^2$, $q=k-1$ and $p=k+1$. Suppose $f$ is a string of $n$ signs with

```math
S(a,d)=\sum_{j=0}^{k-1}f(a+jd)\in\{-1,1\}
```

whenever $d\ge1$ and $a+qd<n$. In fact, for the stability estimate we need only the steps $1\le d\le k$.

Work on the finite set of $(k+1)$-term progressions

```math
\Omega=\{(a,d):1\le d\le q,\quad 0\le a < n-kd\},
\qquad M=|\Omega|=\frac{k^2q}{2}.
```

Write $X_i(a,d)=f(a+id)$ for $0\le i\le k$, $Z=\sum_{i=0}^k X_i$ and $`B=\|Z\|^2`$. All inner products and squared norms are sums over $\Omega$. We will prove

```math
\boxed{B\le \frac{14}{3}k^2\sqrt{k}.} \qquad (1)
```

Why does this measure stability? For every pair $a,a+pd$ in the word,

```math
Z(a+d,d)-Z(a,d)=f(a+pd)-f(a).
```

If the signs differ, one of the two even sums is nonzero and contributes at least four to $B$. Each square is used at most twice. Hence, if $O_p$ counts opposite unordered pairs in a common class modulo $p$,

```math
2O_p\le B. \qquad (2)
```

A class of length $s$ with $b$ signs in the minority contains $b(s-b)\ge bq/2$ opposite pairs, since $s\ge q$. Choosing a majority sign in each class therefore gives a word of period $p$ differing from $f$ at most $B/q$ times.

## 2. A correlation at the ends

Use both orientations of the word. Put

```math
T_{ij}=\langle X_i,X_j\rangle+\langle X_{k-i},X_{k-j}\rangle,
\qquad b_i=\langle Z,X_i+X_{k-i}\rangle.
```

The second term of $T_{ij}$ is the first computed on the reversed string. For $1\le j\le k$,

```math
-2n\le T_{0j}\le0. \qquad (3)
```

Indeed, write each position as $x=kc+u$ with $0\le c,u<k$. The terms with $x$ as the first endpoint have $1\le d\le q-c$, and those with $x$ as the last have $1\le d\le c$. Thus

```math
T_{0j}=\sum_{x=0}^{n-1} f(x)\left(S(x-cj,j)-f(x)\right).
```

The progression fits because $j\le k$. Each summand is zero or $-2$.

For $0\le i<j\le k$, shifting both slots one place changes the start by $d$. In each orientation at most $d$ terms at each end of the range of starts need to be accounted for. Starting at $T_{0,j-i}$ and shifting $i$ times gives

```math
T_{ij}\le 4i\sum_{d=1}^q d=2ikq. \qquad (4)
```

This estimate applies at either end by reflection.

## 3. Comparing neighbouring slots

Deleting either endpoint from $Z$ gives a sum of absolute value one. It follows that $ZX_0=ZX_k=Z^2/2$ pointwise and hence $b_0=B$.

For $0\le i<k$, split off opposite endpoints in the two products. In one orientation we get

```math
\begin{aligned}
ZX_{i+1}&=X_0X_{i+1}+S(a+d,d) f(a+(i+1)d),\\
ZX_i&=X_kX_i+S(a,d) f(a+id).
\end{aligned}
```

The last terms telescope on summing over $a$, with at most $d$ terms of absolute value one at each end. Including the reversed orientation gives

```math
b_{i+1}-b_i\ \ge\ T_{0,i+1}-T_{0,k-i}-4\sum_{d=1}^q d
\ \ge\ -2(n+kq)
```

by (3). In particular $b_i\ge B-4ni$.

## 4. A sum of squares

For $1\le L\le (k+1)/2$ use the first and last $L$ slots,

```math
U=\sum_{i=0}^{L-1}(X_i+X_{k-i}).
```

The previous estimate gives $\langle Z,U\rangle\ge LB-2nL(L-1)$. For the norm, expand

```math
\|U\|^2=\sum_{0\le i,j < L}(T_{ij}+T_{i,k-j}).
```

The $L$ diagonal terms $T_{ii}$ equal $2M$ each. Every other term is at most $2kq\min(i,j)$ by (4), symmetry and reflection. In particular $i<k-j$ for this choice of $L$. Since $\sum_{i,j<L}\min(i,j)=\sum_{s=1}^{L-1}s^2\le L^2(L-1)/3$,

```math
\|U\|^2\le 2LM+\tfrac43 nL^2(L-1).
```

Expanding $`0\le\|LZ-U\|^2`$ now gives

```math
B\le n\left(\frac{16}{3}(L-1)+\frac{q}{L}\right).
```

Set $L=\lceil\sqrt{k}/2\rceil$. Then $L-1<\sqrt{k}/2$ and $q/L\le 2\sqrt{k}$, proving (1).

## 5. Extra positions

Set $t=\lfloor5\sqrt{k}\rfloor$. If $t\ge(k-1)/2$, the [pair-counting theorem](four.md) suffices. Otherwise $k>100$. Suppose we have an avoiding word of length $n+t$ and apply (1) to its first $n$ positions.

Put $h=p/2$. For every $0\le a\le t$, the $k$ terms of step $p$ from $a$ fit, since $qp=n-1$. The sum of the first $q$ of them has absolute value at most two. The $q$ terms from $a+h$ of the same step have sum of absolute value at most four. Indeed they interlace with the $k$ terms from $a$ to form $2k-1$ terms of step $h$. The first and last $k$ terms overlap in one position, giving a total of absolute value at most three. Subtract the $k$ terms from $a$.

The $2(t+1)$ classes just used are distinct, and the first $q$ terms of each lie in the prefix of length $n$. A list of $q$ signs of sum $T$ has $(q^2-T^2)/4$ opposite pairs. Consequently

```math
B\ge 2O_p\ge (t+1)(q^2-10)>\frac{14}{3} k^2\sqrt{k},
```

where $t+1>5\sqrt{k}$ and $q^2-10\ge14k^2/15$ for $k>100$. This contradicts (1).

## 6. An odd divisor removes the error term

Now take a word of length exactly $n$ and an odd divisor $r>1$ of $p$ with $100r^2\le k$. Put $s=p/r$. Write $T_j$ for the sum of the first $q$ signs of residue $j$ modulo $p$, for $0\le j<p$.

For $0\le u<s$, the $r$ classes $u,u+s,\ldots,u+(r-1)s$ interlace to give $rq$ consecutive terms of step $s$. Split these into $r$ blocks of length $q$. Each block can be extended by one term within this progression, using the preceding term for the last block. Hence

```math
\left|\sum_{j\equiv u\bmod s}T_j\right|\le 2r.
```

Choose a sign $\epsilon_j$ for each class with $\epsilon_j T_j=|T_j|$. The sum of $r$ such signs is odd and has absolute value at least one. Within each group,

```math
\sum_j(q-|T_j|)=\sum_j|q\epsilon_j-T_j|\ge q-2r.
```

As $q^2-T_j^2\ge q(q-|T_j|)$, summing over the groups gives

```math
B\ge 2O_p\ge \frac{pq}{2r}(q-2r).
```

After division by $k^2$, the last bound is at least

```math
(1-k^{-2})(5\sqrt k-5/\sqrt k-1)>\tfrac{14}{3}\sqrt k,
```

since $\sqrt k\ge10r\ge30$. This contradicts (1) and proves the second assertion.

For the density statement, fix a finite set of odd primes. Once $k$ is sufficiently large, a possible exception must have $k+1$ indivisible by every prime in that set. By the Chinese remainder theorem the proportion left is the product of $1-1/r$ over the chosen primes, also when restricted to odd $k$. These products tend to zero by the divergence of the sum of reciprocals of primes.

## 7. Formal verification

The [Lean proof](../formal/Erdos176/Stability/Bound.lean) gives the finite theorems **odd_divisor** and **square_all**. The first uses only propext, Classical.choice and Quot.sound, as does **square_large** for odd lengths at least 101. The theorem for all lengths also uses the native computations through 31. The natural density conclusion follows from the elementary argument above.

The main steps in Lean are the [endpoint identity](../formal/Erdos176/Stability/Endpoints.lean), [change of slots](../formal/Erdos176/Stability/Drift.lean), [sum of squares](../formal/Erdos176/Stability/Energy.lean), [cost of opposite pairs](../formal/Erdos176/Stability/Loss.lean), [interlaced columns](../formal/Erdos176/Stability/Blocks.lean) and [majority count](../formal/Erdos176/Stability/Votes.lean). The [parameter choice](../formal/Erdos176/Stability/Parameter.lean) avoids real arithmetic by working with an integer upper bound for $5\sqrt k$.
