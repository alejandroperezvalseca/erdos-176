# Counting errors in the odd columns

Alejandro Perez-Valseca · 21 December 2026 · [Theorem in Lean](../formal/Erdos176/Sectors/Bound.lean) · [Integer calculation](../pruebas/charges.py) · [Independent checks](../pruebas/charges_audit.py) · [Proof guide](universal.md)

**Theorem.** For every $k\ge148$ we have $N(k,2)\le k^2$. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. The [previous theorem](charges.md) gives the result from 152, and also at 149 because $3\mid150$. The even case is elementary. It remains to treat $k=151$.

The point is that the doubling map misses the odd residues. When the half-period is even, both members of an opposite pair have the same parity. We can therefore charge the odd pairs for errors forced by a different progression.

## 1. Errors forced by a step dividing the period

Assume avoidance. Write $p=k+1=2h$, $q=k-1$, and take a strip $[pj,p(q-j))$ of height $s=q-2j$. Write $w_b$ for the [predicted sign](interlace.md) in column $b$ modulo $p$ and $e_b$ for the number of discrepancies with that prediction in the strip. Let $p=rD$ with $r$ odd and $D$ even.

A progression of $p$ sites at step $D$ visits $r$ distinct columns exactly $D$ times each. The sum of the predicted signs has magnitude at least $D$ since the sum over one cycle is odd. The actual sum has magnitude at most two, by removing the last site and using avoidance. Changing a single sign changes the sum by two. Hence each [complete block](../formal/Erdos176/Sectors/Prediction.lean) has at least $(D-2)/2$ discrepancies.

For each odd $b$ with $0\le b < D$, start at $pj+b$ and take $\lfloor s/D\rfloor$ consecutive blocks at step $D$. They are disjoint, and the residues modulo $D$ separate the classes. Thus the [total on the odd columns](../formal/Erdos176/Sectors/Odd.lean) satisfies

```math
E=\sum_{b\ {\mathrm{odd}}} e_b\ \ge\
\frac{D}{2}\left\lfloor\frac{s}{D}\right\rfloor\frac{D-2}{2}.
\qquad (1)
```

At $p=152$ take $D=8$, $r=19$. The four classes each give three discrepancies per block, so $E\ge216$ for $j=1,2,3$ and $E\ge204$ for $j=4,5$.

## 2. Leaving the odd pairs free

Suppose $h$ is even. Put $`I=\{d:w_d\ne w_{2d}\}`$, one representative from each pair $d,d+h$. Put $m_d=e_d+e_{d+h}$ except at $0,h$ where we put $m_d=0$. Define

```math
\begin{aligned}
A(m)&=4m+4\min(2m,p),\\
B(m)&=8m+4\min(4m,p),\\
C(m)&=A(m)+\max(B(m),16m).
\end{aligned}
```

In the [four-shift argument with the exceptional pair removed](../formal/Erdos176/Orbit/Charge.lean), the sum before estimating the doubled shifts is

```math
4\sum_{d\in I} A(m_d)+2\sum_{d\in I} B(m_{2d}).
```

The residues $2d$ for $d\in I$ are distinct and even. For each even pair $b,b+h$ the contribution to the second sum, including its factor two, is at most $4B(m_b)$. For an odd pair the contribution is zero. We can add $64(e_b+e_{b+h})$ on that pair and remain within $4C(m_b)$. Neither deleted column is odd. This proves the [combined estimate](../formal/Erdos176/Sectors/Doubles.lean)

```math
4\sum_{d\in I} A(m_d)+2\sum_{d\in I} B(m_{2d})+64E
\le 4\sum_{d\in I} C(m_d).
```

The [same boundary costs](../formal/Erdos176/Orbit/Variance.lean) as before, with $t=\max(3,j+1)$, now give the [stronger lower bound](../formal/Erdos176/Sectors/Floor.lean) for $4(2j+2)\le p$.

```math
\sum_{d\in I,\ d\ne h} C(m_d)
\ge \frac{3(p^2-4)}{2}-12(t+j+3)p-6p+
4D(D-2)\left\lfloor\frac{s}{D}\right\rfloor .
\qquad (2)
```

## 3. The comparison at 151

Use the [strip comparison with the endpoint sum](charges.md) with $J_j=C$ and $Y_j$ equal to the right side of (2). The 32 averaging weights, their moments and the scale are unchanged. The two lists below are the strip coefficients and the multipliers before scaling, in order from $j=1$ through $10$.

```text
375 340 303 265 227 174 139 103 69 21
65828 513312 364592 207819 187028 0 0 0 0 0
```

The minimum over the paths of ordinary pairs is zero. The [kernel calculation](../formal/Erdos176/Sectors/OneFiftyOne.lean) at 151 gives a strictly positive difference between the lower and upper bounds, namely `7912240830145413885242244568986318`. This contradicts avoidance.

```sh
python3 pruebas/charges.py
python3 pruebas/charges_audit.py
cd formal
lake build Erdos176.Sectors.Bound
```

The second Python calculation builds the actual progressions, checks the disjointness and column multiplicities, enumerates the allowed ordered pairs of error counts and evaluates the path minimum in the opposite direction.
