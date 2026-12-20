# Using the rows and columns of the square

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Cycle/Bound.lean) · [Independent checks](../pruebas/grid.py)

The [truncated count](cap.md) improves the threshold below to 5769.

**Theorem.** [Goss's bound](https://zenodo.org/records/21430486) $N(k,2)\le k^2$ holds in each of the following ranges.

* All $`k\ge12\,348`$.
* All $k\equiv1\pmod4$ with $k\ge8657$.

Consequently $N(2^m-1,2)=(2^m-1)^2$ for every $m\ge14$, by the [periodic construction](../RESULTS.md#the-counterexample).

In the grid heuristic following his conjecture, Goss arranges the signs into a square. We show that its row and column sums determine the sign of a particular progression for all but at most $k$ ordered pairs of opposite diagonal entries. This lets us prescribe the direction used in a [cyclic count](mixed.md) and charge fewer errors.

## 1. The second window

Assume $k$ is odd. As before put $p=k+1=2h$, $q=k-1$. Suppose $f(0),\ldots,f(pq)$ are signs and every $k$-term progression has sum $\pm1$. Write

```math
F_{ij}=f(ki+j),\qquad g_i=F_{ii}=f(pi),\qquad 0\le i,j < k.
```

For $i\ne j$ put $d=i-j$ and $x_t=f(pj+td)$. Signed steps are allowed by reversal. Then

```math
x_0=g_j,\quad x_1=F_{ji},\quad x_k=F_{ij},\quad x_p=g_i.
```

Let $R=\sum_{t=1}^k x_t$. The windows starting at 2 in the two directions have sums $R+g_i-F_{ji}$ and $R+g_j-F_{ij}$, both signs. Define

```math
T_{ij}=(g_i-g_j)(F_{ji}-F_{ij}).
```

For opposite $g_i$ and $g_j$, the configuration $F_{ji}=g_j$, $F_{ij}=g_i$ would make those two sums differ by four. Thus $`T_{ij}\in\{0,4\}`$. If $T_{ij}=0$ and $g_i\ne g_j$, the two crossed entries agree. The two window sums then differ by $2g_i$ and the first is $g_i$. Finally,

```math
\sum_{i,j}T_{ij}=2\sum_i g_i\left(\sum_j F_{ji}-\sum_j F_{ij}\right)\le4k,
```

since rows and columns are $k$-term progressions. For all but at most $k$ ordered pairs with opposite diagonal signs we have

```math
\boxed{S_2:=\sum_{t=2}^{p}x_t=g_i.} \qquad (1)
```

This is the [grid lemma](../formal/Erdos176/Grid/Turn.lean).

## 2. Selecting the positions to check

Take the periodic approximation $w$ from [the stability argument](mixed.md#1-the-periodic-approximation), with $w_{b+h}=-w_b$ and $D$ incorrect positions among the first $pq$ signs. Let $D_b$ count them in residue $b$. The sums of the two columns at $b,b+h$ add up to a number of absolute value at most four. Since their predicted signs are opposite, $|D_b-D_{b+h}|\le2$. Thus for any set of residues $U$ containing no pair $b,b+h$,

```math
\sum_{b\in U}D_b\le (D+p)/2. \qquad (2)
```

We count ordered pairs with $g_i=w_d$ and $g_j=-w_d$. Define the following sets of residues modulo $p$.

```math
A=\{d:w_d=w_{2d}\},\quad C=\{d\in A:2d\in A\},\quad
I=A^c,\qquad J=A\setminus C.
```

Write $P_I,P_J$ for the numbers of these pairs with $d$ in $I,J$ respectively. In either count allow $7k$ exceptions, comprising at most $k$ pairs from (1) and at most $6k$ with $i$ outside $[3,q-3]$. This ensures that all needed sites exist in the first $pq$ positions.

Write $\sigma=g_i=w_d$. If the window of length $k$ starting at $t$ has sum $\sigma$ and the next sign $x_{k+t}$ is also $\sigma$, then $x_t=\sigma$ and the next window has the same sum. Indeed the next window has sum $2\sigma-x_t$ of absolute value one. Starting at $t=2$ gives the following tests.

* **For $d\in I$**, an error must occur at either $p+1$ or 2. Otherwise $x_{p+1}=\sigma$ forces $x_2=\sigma$, contrary to $w_{2d}=-\sigma$.
* **For $d\in J$**, check $p+1$ and $p+2$. If both predictions hold, two shifts force $x_2=x_3=\sigma$. When $w_{3d}\ne\sigma$, position 3 is incorrect. When $w_{3d}=\sigma$, check $p+3$. If this is correct, the next shift forces $x_4=\sigma$, contrary to $w_{4d}=-\sigma$.

Thus the first test uses two positions. The second uses four, with exactly one of $3,p+3$ selected by $d$.

For a fixed role $t$ in a test, its residue is $td$. Doubling is injective on each of $I,J$ since each contains at most one element of each pair $d,d+h$. Also $2J\subseteq I$, so multiplication by 4 is injective on $J$. We need the second test only for odd $h$ and may assume $3\nmid p$ there by the [odd-divisor theorem](stability.md#6-an-odd-divisor-removes-the-error-term). Thus $3d$ determines $d$ and hence which site to check. The position and $d\bmod p$ determine $i,j$ uniquely by [the same range argument as before](mixed.md#3-why-each-site-costs-at-most-d-errors).

For either parity of $h$, apply (2) to $I$ and the bound $D$ to $2I$. This yields

```math
P_I\le7k+(3D+p)/2. \qquad (3)
```

If $h$ is odd, every set of even residues satisfies (2). The set $3J$ also satisfies (2), since multiplication by 3 permutes the residues and preserves the half-turn. Applying (2) to every role gives

```math
P_I\le7k+D+p,\qquad P_J\le7k+2(D+p). \qquad (4)
```

## 3. How many pairs must be tested?

As in the [combined count](mixed.md#4-bounding-the-successful-tests-together), complete $g$ by one arbitrary sign to a cyclic word $G$ of length $p$. Set

```math
\Delta(d)=\#\{i:G_i\ne G_{i-d}\},\qquad L_U=\sum_{d\in U}\Delta(d).
```

For each $d$ exactly half of these changes end in $w_d$. Since the original $g$ has sum $\pm1$, it contains $(k^2-1)/4$ unordered opposite pairs. The full cycle therefore gives at least that many ordered pairs with the prescribed sign. Removing the extra index from both coordinates loses at most $2k$ such pairs. If $P$ denotes the remaining count with no restriction on $d$,

```math
P\ge(k^2-1)/4-2k.
```

For odd $h$, use $2L_A+L_C\le p^2$ from the combined count. This gives

```math
3P_I+P_J\ge3P-(2L_A+L_C)/2\ge3P-p^2/2.
```

Combining with (4) yields $k^2\le20D+168k+25$.

For even $h$ we prove $8L_A\le3p^2$. Set $u=h/2$. Group the residues in fours separated by $u$. Membership in $A$ selects two adjacent members of each group. Rotate their order so that the selected values of $\Delta$ are $a,b$ and the other two are $c,e$ in cyclic order. Put $s=\Delta(u)$. Consecutive values have difference of absolute value at most $s$, and their sum lies between $s$ and $2p-s$. These inequalities follow by counting the three pairwise differences of three signs, whose sum is zero or two. Thus

```math
a+b-c-e\le 2s,\qquad a+b-c-e\le 2p-2s.
```

The minimum of the two upper bounds is at most $p$. Sum over the $p/4$ groups and use $\sum_d\Delta(d)=(p^2-(\sum_i G_i)^2)/2\le p^2/2$. This gives $2L_A\le p^2/2+p^2/4$ as required.

In this case $P_I\ge P-L_A/2\ge P-3p^2/16$. Combining with (3) yields $k^2\le24D+158k+15$.

## 4. Thresholds

Apply $qD\le B+2p$ and $B\le k^2(16(L-1)/3+q/L)$ from [stability](stability.md#4-a-sum-of-squares).

* For even $h$ choose $L=48$. We get $3(k-12349)k^2+570k-198\le0$, impossible for $k\ge12349$.
* For odd $h$ choose $L=40$. We get $3(k-8657)k^2+618k-90\le0$, impossible for $k\ge8657$.

Here $h$ even means $k\equiv3\pmod4$. Together with the [even case](goss.md#even-lengths) the two bounds therefore cover every $`k\ge12\,348`$.

The Lean proofs cover the [error allocation](../formal/Erdos176/Grid/Tally.lean), [window tests](../formal/Erdos176/Grid/Read.lean), [quarter turns](../formal/Erdos176/Grid/First.lean), [lower counts](../formal/Erdos176/Grid/Angles.lean) and [thresholds](../formal/Erdos176/Grid/Compact.lean). The theorems **goss_large**, **goss_one_mod_four** and **exact_mersenne_large** use only propext, Classical.choice and Quot.sound.
