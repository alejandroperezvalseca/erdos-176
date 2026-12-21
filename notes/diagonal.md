# Restricting the second grid test to the strip

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Diagonal/Band.lean) · [Rational check](../pruebas/diagonal.py)

Let $k+1=p=2h$, with $h$ odd and $3\nmid p$. Suppose an avoiding signing exists on $[0,k^2)$. The cyclic word $G$ on the main diagonal is obtained from the $k$ signs at positions $pi$ by appending one sign. In this note that sign is $f(pk)$ in a sign-valued extension of $f$. Write $g=|\sum_i(-1)^iG_i|$.

**Proposition.** For $236\le k < 293$ we must have $2g < p$. The proof works with either choice of the appended sign.

## 1. Charging only the errors in the strip

Keep the notation of the [interior argument](trim.md). For strip $A_j$ write $s=p-2j-2$, $R=p-4j-4$, $t=\max(3,j+1)$, $b=2t+3$. Assume $k\ge25$ and $8(j+1)\le p$. Let $w$ be the reference word with $w_{d+h}=-w_d$ and let $m_d$ count the discrepancies from it in column $d$ of this strip. Write $W_j$ for the sum of column variances.

For a set $S$ containing at most one element of each pair $d,d+h$ the [paired estimate](../formal/Erdos176/Diagonal/Sector.lean) gives

```math
4R\sum_{d\in S}m_d\le W_j .
```

Define $I=\{d:w_d\ne w_{2d}\}$ and let $S$ consist of the odd shifts for which $w_d,w_{2d},w_{4d}$ are not all equal. Put $i_\ast=\sum_{d\in I}\Delta_G(d)$ and $Y=\sum_{d\in S}\Delta_G(d)$, where $\Delta_G$ counts cyclic changes at the given shift.

The [first test](../formal/Erdos176/Trim/Shifts.lean) gives $Ri_\ast\le W_j+bpR$. We now charge the [four positions of the second test](grid.md#2-selecting-the-positions-to-check) in the same strip. Replace all signs outside the strip by their predictions from $w$ when counting discrepancies. This leaves the four observations unchanged whenever both indices are at distance at least $j+3$ from the ends of the original diagonal. For each shift there are at most $2j+6$ discarded indices, and each can play at most one of the two roles in a selected crossing. The appended sign costs at most one further crossing. Each crossing counts twice in $\Delta_G(d)$. There are at most $k$ exceptional ordered pairs from the turn sum. Thus

```math
Y\le2\sum_{d\in S}(m_d+m_{2d}+m_{3d}+m_{4d})+(2j+9)p .
```

Here $|S|\le h$. Each multiplier $1,2,3,4$ is invertible modulo $h$, so each of the four images still contains at most one representative of a pair, with no repetitions. Combining the [four charges](../formal/Erdos176/Diagonal/Costs.lean) gives

```math
RY\le2W_j+(2j+9)pR\le2W_j+2bpR .
```

## 2. Eliminating the alternating sum

Let $T=\sum_d\Delta_G(d)$, let $e$ be the sum over even shifts, and let $a$ be the number of even shifts outside $I$. From the [parity identities](twist.md) we have $2T\ge p^2-4$, $4e=2T-g^2$, $i_\ast\ge e+(2g-p)a$ and $T\le e+Y+pa$.

Assume $2g\ge p$. Multiply the first charge for $Ri_\ast$ by $p$ and the second for $RY$ by $2g-p$. Adding cancels $a$ and gives

```math
2(4g-p)(W_j+bpR)\ge R(g^3-pg^2+p^2g-4g).
```

For $p\ge26$ and $p/2\le g\le p$ the [cubic inequality](../formal/Erdos176/Trim/Heavy.lean) bounds the right side below by $3Rp^2(4g-p)/10$. Consequently the [strip estimate](../formal/Erdos176/Diagonal/Tilt.lean) is

```math
20W_j\ge R(3p^2-20bp).
```

The [two interlaced grids](interlace.md) apply this argument at a second origin and cover the case of two small alternating sums.

## 3. Finite comparison

Use this bound with $M=11$, ramp multiplier $33$ and $C=2950$ in [the projection comparison](projection.md#4-integer-comparison). All fourteen lengths $k=237+4i$ with $0\le i < 14$ have positive excess in (4), the minimum being $680\,046\,078\,871\,951\,020\,771\,487\,948\,800$ at $237$. The independent rational calculation checks 182 endpoints and breakpoints and gives the same minima as the integer allocations.

~~~sh
python3 pruebas/diagonal.py
cd formal
lake build Erdos176.Diagonal.Band
~~~
