# A shorter exclusion at the ends of the diagonal

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Trim/Cutoff.lean) · [Integer checks](../pruebas/trim.py) · [Full proof guide](square.md)

**Theorem.** For all $k\ge482$ we have $N(k,2)\le k^2$. If $k\equiv3\pmod4$, the same result holds for $k\ge428$.

This strengthens the [earlier formal bound from 542](residual.md). The argument keeps its projection and changes how much of each diagonal is available to the first grid test. For a large alternating sum it also charges errors directly to the variance of a pair of columns. Lean checks the argument with the standard mathlib axioms.

The [projection using both orientations](mirror.md) lowers the two thresholds to 422 and 376 respectively.

## 1. Two ways to save rows

Suppose an avoiding string exists for odd $k$. Use $p=k+1=2h$, $q=k-1$, the approximating word $w$ with $w_{b+h}=-w_b$ and the strip $A_j=[pj,p(q-j))$. Put

```math
a=2j+2,\qquad s=p-a,\qquad R=p-2a,\qquad t=\max(j+1,3).
```

Assume $4a\le p$. Let $m_b$ count the disagreements with $w_b$ in the strip and put $u_b=\min(4m_b,p)$. Its variance is $W_j=\sum_b4m_b(s-m_b)$. Write $G_i=f(pi)$ for $0\le i < k$, add one arbitrary sign $G_k$ to complete the cycle, and define

```math
I=\{d:w_d\ne w_{2d}\},\qquad \Delta(d)=\#\{i:G_i\ne G_{i-d}\},
\qquad V=\sum_{d\in I}\min(2\Delta(d),p).
```

For each $d\in I$ there are $\Delta(d)/2$ ordered pairs with $i-v=d\bmod p$, $G_i=w_d$ and $G_v=-w_d$. The [omitted index](../formal/Erdos176/Trim/Completion.lean) $k$ can occur in at most one pair. Its sign determines which of the two roles it can play, and the difference determines the other index.

Keep $t\le i,v < k-t$. The same observation loses at most $2t$ more pairs for each $d$. Now the two sites of the [first grid test](grid.md#2-selecting-the-positions-to-check) are

```math
pi+(i-v),\qquad pv+2(i-v).
```

The first is within $k$ of $pi$. The second is between $pi$ and $pv$. Hence both [belong to the strip](../formal/Erdos176/Trim/Closer.lean). The minimum of three discarded rows ensures the window shifts used by the grid test exist.

The test gives a discrepancy at one of the two sites except for at most $k$ ordered pairs in total. For fixed $d$ and role the site determines the pair. Since $|I|=h$, there are nonnegative errors $\epsilon_d$ with

```math
\Delta(d)\le 2m_d+2m_{2d}+\epsilon_d,
\qquad \sum_{d\in I}\epsilon_d\le 2(1+2t)h+2k\le(2t+3)p.
```

Taking the capped count gives the [first estimate](../formal/Erdos176/Trim/Cost.lean)

```math
V\le\sum_{d\in I}(u_d+u_{2d})+(4t+6)p.
\qquad (1)
```

## 2. Two lower bounds from the capped count

The [paired prices](../formal/Erdos176/Interior/Rates.lean) give $R\sum_{d\in I}(u_d+u_{2d})\le2W_j$. If $h$ is even, the [quartet inequality](cap.md#2-even-half-period) gives $4V\ge k^2-1$. If $h$ is odd and $g=|\sum_i(-1)^iG_i|\le p/2$, the [alternating sum estimate](twist.md#2-small-alternating-sum) gives $9V\ge2p^2-18$. Applying (1) yields, respectively,

```math
\begin{aligned}
8W_j&\ge R\big(p^2-(16t+26)p\big),\\
9W_j&\ge R\big(p^2-(18t+27)p-9\big).
\end{aligned}
\qquad (2)
```

## 3. Paying for an uncapped count

Suppose $h$ is odd, $2g\ge p$ and $3\nmid p$. We will use the two counts from [the large alternating sum argument](twist.md#3-large-alternating-sum). For a pair of columns write $x=m_b$, $y=m_{b+h}$. We have $0\le x,y\le p/2$ by the choice of reference signs on the full columns, and $x\le y+a$ by [interlacing](../formal/Erdos176/Grid/Sector.lean) and deletion of $2j$ rows.

We claim that $Rx\le x(s-x)+y(s-y)$. For $x\le a$ the first term suffices. For $x\ge a$ use

```math
y(s-y)-(x-a)(p-x)=(y-x+a)(p-x-y)\ge0,
\qquad (x-a)(p-x)\ge x(x-a).
```

Consequently each set $S$ selecting one residue per pair satisfies $4R\sum_{b\in S}m_b\le W_j$. Apply this [pair bound](../formal/Erdos176/Trim/Sector.lean) to $I$ and to its doubles, which select one member of each pair since $h$ is odd.

Let $B=\sum_{d\in I}\Delta(d)$. Let $Y$ be the sum of $\Delta(d)$ over odd $d$ with $d\in I$ or $2d\in I$. The uncapped estimate in Section 1 gives the first line below since $t\le j+3$. For the second, the full-column count gives $Y\le4D+22k+4$ and the [strip estimate](../formal/Erdos176/Interior/Distance.lean) gives $2R(D-2jp)\le W_j$, where $D$ counts all disagreements before deletion. Thus the [two counts](../formal/Erdos176/Trim/Shifts.lean) satisfy

```math
RB\le W_j+(2j+9)pR,\qquad
RY\le2W_j+(8j+22)pR.
\qquad (3)
```

Write $T=\sum_d\Delta(d)$, $e=\sum_{d\ {\rm even}}\Delta(d)$ and $b$ for the number of even residues outside $I$. By [the same alternating sum identities](twist.md),

```math
2T\ge p^2-4,\quad 4e=2T-g^2,\quad e+(2g-p)b\le B,\quad T\le e+pb+Y.
```

Multiply the last two inequalities by $p$ and $2g-p$ respectively and cancel $b$. This gives

```math
pB+(2g-p)Y\ge(2p-2g)e+(2g-p)T
\ge(g^3-g^2p+gp^2-4g)/2.
```

For $p\ge26$ we have

```math
\begin{aligned}
16\big(10(g^3-g^2p+gp^2-4g)-3p^2(4g-p)\big)
&=(10g+5p)(4g-3p)^2\\
&\quad+(3p-2g)p^2-640g\ge0.
\end{aligned}
```

Moreover $(4g-p)(10j+31)-3p(2j+9)-3(2g-p)(8j+22)=8(j+1)(p-g)\ge0$. Substitute (3) and divide by $4g-p>0$ to get the [third estimate](../formal/Erdos176/Trim/Heavy.lean)

```math
60W_j\ge R\big(9p^2-(620+200j)p\big).
\qquad (4)
```

## 4. Integer comparison

Use (2) and (4) in the [residual comparison](residual.md#4-a-single-comparison-at-the-threshold). For each fixed $j$, the coefficient of $p$ is constant as $k$ increases, so the same scaling argument applies. The following differences are the left side minus the right side of equation (3) in that note.

| Case | $K$ | $M$ | $L$ | Excess |
|---|---:|---:|---:|---:|
| Even $h$ | 435 | 25 | 10 | 223217065843200 |
| Odd $h$, $2g\le p$ | 487 | 25 | 10 | 551624260352088 |
| Odd $h$, $2g\ge p$ | 473 | 19 | 11 | 2078842486421184 |

Each excess is positive. The [divisor theorem](residual.md#5-seven-strict-inequalities) already covers $3\mid p$ for $k\ge182$. In the class $k\equiv3\pmod4$ this includes $431$, the only such length between $428$ and $434$. In the class $k\equiv1\pmod4$ it includes $485$, the only such length between $482$ and $486$. This proves the theorem.

~~~sh
python3 pruebas/trim.py
cd formal
lake build Erdos176.Cycle.Bound
~~~
