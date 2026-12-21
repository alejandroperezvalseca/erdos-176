# Paying for a quartet with two column pairs and their common double

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Quartets/Cutoff.lean) · [Independent arithmetic](../pruebas/quartets.py) · [Proof guide](square.md)

**Theorem.** For every $k\ge242$, we have $N(k,2)\le k^2$. In particular $N(255,2)=65\,025$ by the [periodic construction](../RESULTS.md#the-counterexample).

The [case of odd half-period](interlace.md) covers $k\equiv1\pmod4$. Here we use the same comparison on the remaining odd lengths. This gives a Lean proof of the threshold from the [earlier quartet argument](quarter.md) with a single reference word for all strips.

## 1. Cyclic changes

Assume an avoiding signing exists with $p=k+1=2h$ a multiple of four. Use the two completed diagonals and write $D$ for the **sum** of their change counts, so $\sum_d D(d)\ge p^2-4$. In the strip of height $s=p-a$, $a=2j+2$, let $m_d$ count the discrepancies in column $d$ and $M_d=m_d+m_{d+h}$. Write $t=\max(3,j+1)$ and $b=t+j+3$. By [(1) of the grid count](interlace.md#2-a-joint-charge-for-the-first-observation), for the set $I$ of initial shifts there are $l_d\ge0$ such that

```math
2D(d)\le4(M_d+M_{2d})+l_d\quad(d\in I),\qquad \sum_{d\in I}l_d\le4bp .
```

Group shifts modulo $p/4$. The two members of $I$ in each quartet are adjacent, since they occupy different opposite pairs. If these shifts are $d,e$ in cyclic order set $X=D(d)+D(e)$, let $Y$ be the sum of the other two counts, and put $z=D(p/4)$. Triangle and perimeter inequalities give

```math
z\le X,\qquad Y\le X+2z,\qquad Y\le4p-z.
```

Thus $X+Y\le4X$ and $3Y\le X+8p$. Combining them gives the [quartet inequality](../formal/Erdos176/Quartets/Angles.lean)

```math
3(X+Y)\le4X+8\min(X,p).
```

## 2. Collecting the charges

The doubled shifts give the same pair of columns. With $x=M_d$, $y=M_e$, $u=M_{2d}=M_{2e}$ we have $2X\le4(x+y+2u)+l_d+l_e$. Put

```math
A(m)=16m+16\min(2m,p),\qquad B(m)=16m+8\min(4m,p).
```

The [two adjacent contributions](../formal/Erdos176/Quartets/Charge.lean) satisfy

```math
6(X+Y)\le A(x)+A(y)+2B(u)+12(l_d+l_e).
```

Indeed $2\min(X,p)\le2\min(2x,p)+2\min(2y,p)+2\min(4u,p)+l_d+l_e$. Each pair occurs once at the first observations and at most twice as a doubled pair before identifying the two equal contributions. This follows because $2I$ comprises all even residues exactly once. Set

```math
P(m)=12m+4\min(2m,p)+4\min(4m,p).
```

Then $A(m)+2B(m)=4P(m)$. Summing over quartets gives the [total charge](../formal/Erdos176/Quartets/Total.lean)

```math
3p^2-12-24bp\le 2\sum_{d\in I} P(M_d). \qquad (1)
```

## 3. The last interval of the price calculation

For one pair let $m=M_d$ and $z=m_d-m_{d+h}$. We have $0\le m\le p$ and

```math
|z|\le \min(m,a,p-m).
```

The last term follows from $2m_d,2m_{d+h}\le p$. It matters at $243$. The contribution to $W_j$ is $V=2m(2s-m)-2z^2$. For $4a\le p$, define

```math
\lambda=\min\left(\frac{p-2a}{10},\frac{7p^2-8pa-16a^2}{72p}\right).
```

We claim $V\ge\lambda P(m)$. For $m\le a$ we have $V\ge4m(p-2a)$ and $P(m)\le36m$. When $m\ge s$, the bound $|z|\le p-m$ gives

```math
V\ge 2p(p-2a)+4(p-m)(m-s)\ge 2p(p-2a),\qquad P(m)\le20p.
```

Between $a$ and $s$ use $|z|\le a$. The difference $2m(2s-m)-2a^2-\lambda P(m)$ is concave on each subinterval cut at $p/4,p/2$. We already have the endpoint bounds. At $p/4$ use the second coefficient in $\lambda$. At $p/2$ the first coefficient suffices because $p^2+8pa-20a^2\ge0$. Lean verifies [the three segments](../formal/Erdos176/Quartets/Price.lean) after multiplying the coefficient by $360p$.

By (1) the [resulting lower bound](../formal/Erdos176/Quartets/Conversion.lean) is

```math
W_j\ge\frac{\lambda}{2}(3p^2-12-24bp).
```

## 4. Seven comparisons

Use the [finite projection](projection.md#4-integer-comparison) with $M=11$, multiplier $32$, $C=2800$, and denominator $720p$. The seven lengths $k=243+4i$ with $0\le i < 7$ have positive excess, with the smallest value $274\,304\,885\,334\,448\,383\,265\,487\,251\,046\,400$ at $243$. This reaches the earlier theorem starting at $268$ for $k\equiv3\pmod4$. Even lengths follow from the elementary argument.

The [independent calculation](../pruebas/quartets.py) checks all 19,712 positive pair totals across those seven lengths and eleven strips. It minimizes the exact ratio with fractions, recovers the same price and recomputes the comparison at 91 candidate minima. Together with [the other half-period](interlace.md) this leaves just 22 of the original 1,724 lengths outside these analytic estimates. The matrix proofs cover them separately.

~~~sh
python3 pruebas/quartets.py
cd formal
lake build Erdos176.Quartets.Cutoff Erdos176.Cycle.Bound
~~~
