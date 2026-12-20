# A sharper estimate for four shifts

Alejandro Perez-Valseca · 20 December 2026 · [Integer calculation](../pruebas/quarter.py) · [Rational check](../pruebas/quarter_audit.py)

**Theorem.** [Goss's bound](https://zenodo.org/records/21430486) holds for every $k\ge242$. This note treats $243$ and $247$ by a written argument and a finite Python calculation. The [even case](goss.md#even-lengths) and [the theorem from 248](reverse.md) supply the rest.

## 1. Keeping the two bounds on the same pair

Use the [two interlaced diagonals](twin.md#2-two-diagonal-strings), with $p=k+1=2h$, $q=k-1$, $4\mid p$. The average cyclic change count $\Delta(d)$ has sum $T\ge p^2/2-1$. The set $I$ selects one member of each pair of shifts separated by $h$.

In each quartet of shifts separated by $p/4$ the two selected shifts are adjacent. Rotate so that the distances in order are $a,b,c,e$, with $a,b$ selected. Put $z=\Delta(p/4)$, $X=a+b$, $Y=c+e$. The triangle and perimeter inequalities for three binary signs give

```math
z\le X,\qquad Y\le X+2z,\qquad Y\le 2p-z.
```

Consequently $X+Y\le4X$. Adding the first upper bound on $Y$ to twice the second gives $3Y\le X+4p$. Combining these two estimates gives

```math
3(X+Y)\le4X+4\min(2X,p). \qquad (1)
```

This uses the total of the two selected shifts before truncation.

## 2. A contribution from each column pair

In $A_j=[pj,p(q-j))$, write $s=q-2j$. As in the [grid count](twin.md#3-counting-inside-the-strip), let $M_d$ count disagreements with the minimizing reference signs in the pair of columns indexed by $d\bmod h$. For $d\in I$,

```math
\Delta(d)\le M_d+M_{2d}+\epsilon_d,\qquad
\sum_{d\in I}\epsilon_d\le (2j+4)p=:E.
```

Here we use the [balanced endpoint count](reverse.md#2-lower-bounds-in-the-strips). In each quartet the selected shifts have the same double modulo $h$. If their two counts are $x,y$ and their common doubled count is $u$, then $X\le x+y+2u$ plus the two errors. The right side of (1) increases by at most twelve per unit of error.

Each column pair occurs once among the first two roles across all quartets and at most once as a common double. Indeed the quartets are indexed by residues modulo $p/4$, and doubling sends these injectively into the residues modulo $h$. Subadditivity of the truncation in (1) now gives

```math
3T-12E\le\sum_{b=0}^{h-1} P(M_b),\qquad
P(m)=12m+4\min(2m,p)+4\min(4m,p).
```

The [variance calculation](twin.md#4-converting-the-count-to-variance) gives at least $V(m)=2m(2s-m)-2\min(m,2j+2)^2$ per pair with $M_b=m$. This holds because the absolute difference of the two error counts is at most both $m$ and $2j+2$. Optimality gives $m\le s$. Since $P(0)=0$ and the target below is positive in the ranges used,

```math
W_j\ge\left\lceil
3\big(p^2/2-1-4E\big)
\min_{1\le m\le s}\frac{V(m)}{P(m)}
\right\rceil. \qquad (2)
```

## 3. Finite comparison

Use (2) for $0\le j\le10$ in the [two-orientation comparison](reverse.md#5-integer-comparison), with length 10 and height 32. For $W=W_0$ use the lower bound (2) and the trivial upper bound $pq^2$. Divide this integer range into at most 8,192 intervals of width $\lceil(pq^2-W_{\min}+1)/8192\rceil$, shortening the last one if needed. On each interval the lower bound for $`\|H\|^2`$ exceeds the [upper bound](kernel.md#4-four-slots). After clearing denominators the minimum differences are $3\,619\,831\,846\,064\,943\,360\,000$ for $243$ and $12\,239\,011\,715\,963\,884\,800\,000$ for $247$.

~~~sh
python3 pruebas/quarter.py
python3 pruebas/quarter_audit.py
~~~

The second program checks (1) on small cycles and on averages of change counts. It recomputes (2) using fractions, sums over ordered pairs of slots and checks both minimum differences.
