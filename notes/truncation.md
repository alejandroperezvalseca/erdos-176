# Two thresholds for the change count

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Truncation/Cutoff.lean) · [Independent arithmetic](../pruebas/truncation.py) · [Proof guide](square.md)

**Theorem.** For every $k\ge218$, $N(k,2)\le k^2$.

The [restored-row proof](restore.md) covers $k\ge226$. Below this, even lengths follow directly. Divisors $5,3,7$ of $k+1$ cover $219,221,223$ respectively. This leaves $225$, for which we improve the [joint diagonal estimate](interlace.md#3-odd-half-period-two-small-alternating-sums).

## 1. An auxiliary threshold

Suppose an avoiding string exists, $p=k+1=2h$, and $h$ is odd. Take the reference word $w$, initial shifts $I$ and two completed words of [the interlaced grids](interlace.md#1-two-cyclic-words). Let $G$ denote either completed word. Put $g=|\sum_i(-1)^i G_i|$ and suppose $2g\le p$. Let $\Delta(d)$ count the indices where $G_i\ne G_{i-d}$. Write $E$ for the even residues and $e=\sum_{d\in E}\Delta(d)$. Then

```math
4e\ge p^2-g^2-4,\qquad
\Delta(d)\le p-g,\quad \Delta(d+h)\ge g \quad(d\in E).
```

The first estimate follows by counting changes separately in each parity class. Their two sums have difference of absolute value $g$ and total of absolute value at most two. The other estimates follow by applying the [alternating sign change](../formal/Erdos176/Interior/Twist.lean) to $G$.

Put $L(d)=\min(2\Delta(d),p)$ and $T(d)=\min(6\Delta(d),2p)$. The [earlier estimates](../formal/Erdos176/Interior/Light.lean) give $\sum_{d\in I}L(d)\ge e$ and $9\sum_{d\in I}L(d)\ge2p^2-18$. The new ingredient is

```math
(p-g)\sum_{d\in I} T(d)\ge 2p e. \qquad (1)
```

If $3g\le p$, use the bijection $d\mapsto2d$ from $I$ onto $E$. We have $\Delta(2d)\le2\Delta(d)$ and $\Delta(2d)\le p-g$. Hence $2p\Delta(2d)\le(p-g)T(d)$, proving (1).

If $3g\ge p$, for each even $d$ take the unique member of $\{d,d+h\}$ in $I$. If it is $d$, use $2p\le6(p-g)$ and $\Delta(d)\le p-g$. If it is $d+h$, we have $T(d+h)=2p$. In both cases its contribution to the left side of (1) is at least $2p\Delta(d)$.

Since $2g\le p$, equation (1) implies $2\sum_{d\in I}T(d)\ge p(p+g)-8$. This gives the [combined bound](../formal/Erdos176/Truncation/Change.lean)

```math
\sum_{d\in I}(6L(d)+T(d))\ge2p^2-16. \qquad (2)
```

For $3g\le p$ use $\sum L\ge e$ and $g(p-3g)\ge0$. For $3g\ge p$ use $9\sum L\ge2p^2-18$ and $pg\ge p^2/3$.

## 2. Paying for the two thresholds together

In strip $j$ let $a=2j+2$, $s=p-a$, $b=2\max(3,j+1)+3$ and assume $4a\le p$. Write $M_d$ for the total discrepancy count in the two opposite columns at $d$ and $d+h$. Define

```math
F(m)=6\min(2m,p)+\min(6m,2p).
```

Assume both completed words have $2g\le p$. Their change counts have sum $D(d)$, and the [charge on both grids](interlace.md#2-a-joint-charge-for-the-first-observation) gives $2D(d)\le4(M_d+M_{2d})+l_d$ with $\sum_{d\in I}l_d\le4bp$. The two values of $6L(d)+T(d)$ therefore add to at most $2F(M_d)+2F(M_{2d})+9l_d$. Doubling permutes the opposite pairs since $h$ is odd. Summing and applying (2) twice gives

```math
\sum_{d\in I}F(M_d)\ge p^2-8-9bp. \qquad (3)
```

For $m=M_d$ let $z$ be the difference of the two error counts. Here $0\le m\le p$ and $|z|\le\min(a,m)$. Set $c=5p^2-6pa-9a^2$. The [pair inequality](../formal/Erdos176/Truncation/Pair.lean) is

```math
cF(m)\le27p\big(2m(2s-m)-2z^2\big).
```

Indeed, for $m\le a$ use $z^2\le m^2$ and $6p(p-2a)-c=(p-3a)^2$. Otherwise use $z^2\le a^2$. The resulting difference of right and left sides is concave on each interval with endpoints among $a,p/3,p/2,p$. At $p/3$ the difference is zero, and at $p/2$ it equals $p(p-6a)^2/2$. From $p/2$ to $p$ the quadratic is bounded below by its value at $p/2$ since $4a\le p$. This proves the inequality at every point.

The expression in parentheses is the variance of the two columns. Each pair occurs once, so (3) gives the [new lower bound](../formal/Erdos176/Truncation/Price.lean)

```math
27pW_j\ge(5p^2-6pa-9a^2)(p^2-8-9bp).
```

## 3. Length 225

Apply the [restored projection](restore.md) with $M=10$, ramp multiplier 36 and $C=2750$ in the case just proved. If either alternating sum has magnitude at least $p/2$, use $M=11$, multiplier 34 and $C=2800$, with the [main diagonal](diagonal.md) or [shifted diagonal](interlace.md#4-a-large-alternating-sum) respectively. Here $p=226$ is coprime to three. All three comparisons have positive excess in the Lean kernel.

The [independent calculation](../pruebas/truncation.py) checks the three minima at 38 breakpoints and tests the scalar bound on 2,260 positive pair totals. For periods 6, 10, 14 and 18 it also checks (2) on every eligible word up to global sign, 70,703 words in total. For each word it takes the smaller contribution in every opposite pair. The [combined theorem](../formal/Erdos176/Cycle/Bound.lean) uses only the standard mathlib axioms.

~~~sh
python3 pruebas/truncation.py
cd formal
lake build Erdos176.Truncation.Cutoff Erdos176.Cycle.Bound
~~~
