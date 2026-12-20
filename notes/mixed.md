# Goss's conjecture from length 57,284 onwards

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Cycle/Bound.lean) · [Independent checks](../pruebas/large.py)

The [grid argument](grid.md) lowers the threshold to 12,348. This note gives the two cyclic tests that it uses.

**Theorem.** For every integer $`k\ge57\,284`$,

```math
\boxed{N(k,2)\le k^2.}
```

This proves [Goss's conjectured bound](https://zenodo.org/records/21430486) in this range. The [periodic construction](../RESULTS.md#the-counterexample) then yields

```math
\boxed{N(2^m-1,2)=(2^m-1)^2\quad\text{for every }m\ge16.}
```

The [earlier cyclic count](large.md) required $`k\ge1\,000\,000`$. We refine it in two ways. A short run of two equal signs already yields useful information, even if the run stops before the fourth sign. Also, the value at the first incorrect position determines which of several candidate pairs to count.

## 1. The periodic approximation

By the [even case](goss.md#even-lengths) we may assume that $k$ is odd. Write $p=k+1=2h$, $q=k-1$ and suppose that every $k$-term progression in a word $f$ of $k^2$ signs has sum $\pm1$. Use indices from $0$ to $pq$. We can assume $3\nmid p$, by the [odd-divisor theorem](stability.md#6-an-odd-divisor-removes-the-error-term) with $r=3$.

Let $B$ be the sum of the squares of all $p$-term progression sums. By [stability](stability.md#4-a-sum-of-squares) and the [choice of opposite signs](large.md#1-opposite-halves), there is a sign function $w$ on the residues modulo $p$ with $w_{b+h}=-w_b$ such that

```math
D=\#\{0\le x < pq:f(x)\ne w_x\},\qquad qD\le B+2p,
\qquad B\le k^2\left(\frac{16}3(L-1)+\frac qL\right). \qquad (1)
```

Here $1\le L\le p/2$ is free and the indices of $w$ are always read modulo $p$.

## 2. Two tests for the same pair

The $k$ signs $g_i=f(pi)$, $0\le i\le q$, have sum $\pm1$, so there are $(k^2-1)/4$ unordered opposite pairs. As in the [orientation argument](large.md#2-orienting-an-opposite-pair), choose the direction $j\to i$ in each pair for which

```math
d=i-j,\qquad x_t=f(pj+td),\qquad
\sum_{t=1}^k x_t=g_i=x_p=\sigma.
```

We can discard at most $6k$ pairs to ensure $3\le i\le q-3$. This places all seven sites $x_1,\ldots,x_4,x_{p+1},\ldots,x_{p+3}$ in the first $pq$ positions. At both sites with subscript congruent to $t$ modulo $p$ the predicted sign is $w_{td}$.

The window $x_1,\ldots,x_p$ has sum $2\sigma$. Its first and last signs must equal $\sigma$, since deleting either gives a $k$-term window. As long as $x_{p+t}=x_t$, shifting from start $t$ to $t+1$ preserves the sum.

Define two sets of residues

```math
A=\{d:w_d=w_{2d}\},\qquad C=\{d\in A:2d\in A\}.
```

Check the sites in the order

```math
1,\quad p+1,\quad 2,\qquad p+2,\quad 3,\quad p+3,\quad 4.
```

* If the first three agree with the predictions, the first shift gives $x_1=x_2=\sigma$. Hence $g_i=w_d$ and $d\in A$.
* If all seven agree, three shifts give $x_1=x_2=x_3=x_4=\sigma$. Hence $g_i=w_d$ and $d\in C$.

Give each pair three units. Two units go to the first test and one to the second. Charge each failed test to its first incorrect position. The first three sites can cost three units each. The last four can cost one each.

## 3. Why each site costs at most $D$ errors

Fix the role, early or late, and the index $t$. From the position $x$ we know $td\bmod p$. Knowing $d\bmod p$ would determine the pair uniquely. Indeed, if two steps differ by $mp$, equality of the positions forces their $i$ indices to differ by $(p-t)m$ at an early site or their $j$ indices by $-(p+t)m$ at a late site. The respective ranges have widths $q-6$ and $q$, so $m=0$.

For $t=1,3$ multiplication by $t$ is invertible modulo $p$. For doubling, the only ambiguity is between two residues separated by $h$, whose predicted signs are opposite.

* At site 2 the earlier checks force $w_d=x_2$. The actual sign at the incorrect position therefore selects $d$ from the two candidates.
* At site $p+2$ we already know $d\in A$, which selects exactly one of the two.
* At site 4 the earlier checks force $x_4=w_{2d}$ and $d\in A$. Given $4d$, the actual sign $x_4$ selects $2d$ and then membership in $A$ selects $d$.

Thus a given incorrect position can be charged by at most one pair per role. At most $(3\cdot3+4)D=13D$ units are charged in total.

## 4. Bounding the successful tests together

Complete $g$ by one arbitrary sign to a cyclic word $G$ of length $p$. Define

```math
\Delta(d)=\#\{i:G_i\ne G_{i-d}\},\qquad
L_S=\sum_{d\in S}\Delta(d),\qquad R(d)=p-\Delta(d).
```

For fixed $d$ exactly half of these sign changes end in $w_d$, by summing $G_i-G_{i-d}$ around the cycle. The residues of $i$ and $d$ determine the original pair. Hence at most $(2L_A+L_C)/2$ units can pass.

The three signs $G_i,G_{i-d},G_{i-2d}$ yield at most two opposite pairs. Summing over $i$ gives $2\Delta(d)+\Delta(2d)\le2p$, or $\Delta(d)\le R(d)+R(2d)$. Exactly one of $d,d+h$ belongs to $A$, so $|A|=p/2$ and doubling is injective on $A$. Both $C$ and $2C$ lie in $A$. Consequently

```math
L_C\le\sum_{d\in C}R(d)+\sum_{d\in2C}R(d)
\le 2\sum_{d\in A}R(d)=p^2-2L_A.
```

This is the reason for counting the short test twice.

## 5. Conclusion

Counting all units, including those from discarded pairs, gives

```math
\frac{3(k^2-1)}4\le \frac{p^2}2+13D+18k,
\qquad k^2\le52D+76k+5.
```

By (1), $(k-1)(k^2-76k-5)\le52(B+2p)$. Taking $L=104$ in (1) and simplifying gives

```math
(3k-171851)k^2\le198k+594.
```

For $`k\ge57\,284`$ the factor $3k-171851$ is at least one and $k^2>198k+594$. This contradiction proves the theorem.

The Lean development verifies the [joint cyclic inequality](../formal/Erdos176/Cycle/Mixed.lean), [selection of a unique step](../formal/Erdos176/Cycle/Selection.lean), [error count](../formal/Erdos176/Cycle/Charge.lean), [first failed comparison](../formal/Erdos176/Cycle/Prefix.lean), [combined count](../formal/Erdos176/Cycle/Joint.lean) and [numerical threshold](../formal/Erdos176/Cycle/Threshold.lean). The theorems **goss_large** and **exact_mersenne_large** use only propext, Classical.choice and Quot.sound.
