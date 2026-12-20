# The alternating sum of one diagonal

Alejandro Perez-Valseca · [Lean proof](../formal/Erdos176/Interior/Threshold.lean) · [Independent integer checks](../pruebas/twist.py) · [Full proof guide](square.md)

**Theorem.** For $k\equiv1\pmod4$ and $k\ge1006$ we have $N(k,2)\le k^2$. The [other odd lengths](interior.md) are covered from 894 and [even lengths](goss.md#even-lengths) from 2. Hence the square bound holds from 1006 using only the standard mathlib axioms.

The [full computer-assisted proof](square.md) already gives the same bound at every length. Here we extend its formalized range with a single diagonal, using the alternating sum to choose between two grid estimates. The choice is fixed for all strips.

The [projection after subtracting the end average](residual.md) uses the estimates below to reduce the Lean threshold to 542.

## 1. Flipping the odd positions

Use the notation of the [interior rows](interior.md). Suppose $f$ avoids the conclusion and set $p=k+1=2h$, with $h$ odd. Write $w$ for the reference word, $w_{x+h}=-w_x$. Complete the $k$ diagonal signs $f(pi)$ to a cyclic word $G$ of length $p$ with one arbitrary sign. Define

```math
H_x=(-1)^xG_x,\qquad g=\left|\sum_x H_x\right|,\qquad
\Delta(d)=\#\{x:G_x\ne G_{x-d}\}.
```

Write $M(S)=\sum_{d\in S}\Delta(d)$, $T=M(\mathbb Z/p\mathbb Z)$ and $e=M(E)$ where $E$ consists of the even residues. For any sign word the total number of changes over all shifts is half the difference between $p^2$ and the square of its sum. Every shift has at most twice the size of the minority as its number of changes. In passing from $G$ to $H$ we preserve the even changes and complement the odd ones. Since $|\sum_x G_x|\le2$, these facts give

```math
2T\ge p^2-4,\qquad 4e=2T-g^2,\qquad
\Delta(d)\le p-g,\quad \Delta(d+h)\ge g\quad (d\in E).
\qquad (1)
```

Indeed the total for $H$ is $e+p^2/2-(T-e)$. See the [formal calculation](../formal/Erdos176/Interior/Twist.lean).

Let $I$ be the set of residues with $w_d\ne w_{2d}$, $J$ those outside $I$ with $2d\in I$, and $C$ the remaining residues. The set $I$ contains one member of each pair $d,d+h$. Its doubles are exactly $E$. Define

```math
F=E\setminus I,\quad a=|F|,\quad r=M(F),\quad i=M(I),\qquad
V=\sum_{d\in I}\min(2\Delta(d),p).
```

In particular $r\le(p-g)a$. The [doubling inequality](cap.md) gives $e\le V$.

## 2. Small alternating sum

Suppose $2g\le p$. For $d\in E$, (1) gives

```math
(p-g)\min(2\Delta(d),p)\ge p\Delta(d),\qquad
\min(2\Delta(d+h),p)\ge2g.
```

Sum the first bound over $E\setminus F$ and the second over $F$. Together these represent every element of $I$ once. Thus

```math
(p-g)V\ge p(e-r)+2g(p-g)a\ge p(e-r)+2gr\ge 2ge.
```

For $3g\le p$ use $V\ge e\ge(p^2-4-g^2)/4$. For $p\le3g$ the last display gives $V\ge g(p+g)/2-2g/(p-g)$. Both estimates imply the [same bound](../formal/Erdos176/Interior/Light.lean)

```math
9V\ge 2p^2-18.
\qquad (2)
```

## 3. Large alternating sum

Suppose $2g\ge p$, $p\ge260$ and $3\nmid p$. Write $D$ for the number of discrepancies on the full columns. By (1) and the [first grid test](grid.md), including the missing index and the endpoint allowances,

```math
e+(2g-p)a\le e-r+ga\le i\le2D+20k+2.
\qquad (3)
```

Consider only the **odd** residues in $I\cup J$. Denote this set by $S$ and put $Y=M(S)$. The map $d\mapsto2d$ on $C$ is injective with image in $F$, so $M(C)\le pa$. We get

```math
T\le e+Y+pa,\qquad Y\le4D+22k+4.
\qquad (4)
```

For the second inequality apply the two grid tests to $S$ together. Use the late site at 1. At 2 take the early site for $I$ and the late site for $J$. For $J$ also inspect the site at 3 selected by the test and the early site at 4. Every multiplier $1,2,3,4$ is invertible modulo $h$, and $S$ projects injectively modulo $h$. Thus the second site can depend on the step with no loss of injectivity. Each role costs at most $(D+p)/2$ discrepancies, since paired column counts differ by at most two. The [shared count](../formal/Erdos176/Interior/Shared.lean) has a single allowance of $7k$ ordered pairs on the square and $4k$ changes for its completion. Hence $Y\le4(D+p)+14k+4k$.

Multiply (3) by $p$ and (4) by $2g-p$ to eliminate $a$. Set $m=8g-2p$. By (1),

```math
2mD\ge L=(p-g)(p^2-g^2-4)+(2g-p)(p^2-4)
          -40p^2-44p(2g-p).
```

With $x=4g-3p$, the following identity gives a positive remainder.

```math
\begin{aligned}
8\big(20L+(320p-3p^2)m\big)
&=(10g-5p)x^2+10p(x+80)^2\\
&\quad+(3p-2g)p^2+320p^2-64000p-640g .
\end{aligned}
```

Indeed the last line is at least $p(p^2+320p-64640)>0$. As $m>0$ this proves the [distance estimate](../formal/Erdos176/Interior/Heavy.lean)

```math
40(D+8p)\ge3p^2.
\qquad (5)
```

## 4. From the diagonal to the strips

For $4(2j+2)\le p$ use (2) in the [truncated count and paired estimate](interior.md#2-paying-for-the-two-roles-together). Alternatively, use (5) with the loss of at most $2jp$ errors in deleting rows. The [two resulting inequalities](../formal/Erdos176/Interior/Tilted.lean) are

```math
\begin{aligned}
9W_j &\ge(k-4j-3)(p^2-9-(18j+108)p)
       \ge(k-109-22j)k^2,\\
20W_j &\ge(k-4j-3)(3p^2-(320+80j)p)
       \ge(3k-323-92j)k^2 .
\end{aligned}
```

Write each as $dW_j\ge(r_0 k-A-Bj)k^2$. As in the [projection argument](interior.md#4-a-single-projection), an avoiding word would make the following polynomial nonpositive.

```math
3L\sum_{j=0}^{M-1}(9k+6z-168j)(r_0 k-A-Bj)
-128dk(16L(L-1)+3(k-1)).
```

| Case | $K$ | $r_0$ | $A$ | $B$ | $d$ | $z$ | $M$ | $L$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Small | 1011 | 1 | 109 | 22 | 9 | 309 | 42 | 14 |
| Large | 980 | 3 | 323 | 92 | 20 | 299 | 29 | 14 |

In powers of $t=k-K$ the two polynomials are

```math
\begin{aligned}
12\,420t^2+10\,066\,752t+11\,268\,108,\\
25\,206t^2+22\,258\,006t+17\,688\,524.
\end{aligned}
```

Both are positive for every $t\ge0$. If $3\mid p$ the [divisor theorem](stability.md#6-an-odd-divisor-removes-the-error-term) applies from 900. The only $k\equiv1\pmod4$ between 1006 and 1010 is $1009$, where $5\mid1010$ and the [bound for divisor five](odd.md) applies. This proves the theorem.

## 5. Checks

The independent program enumerates all reference words and every diagonal with sum of absolute value at most two at periods $2,6,10,14$. It checks the cubic identity on a separate set of integer inputs and recovers both quadratics by finite differences. Lean proves the statements with their full quantifiers.

~~~sh
python3 pruebas/twist.py
cd formal
lake build Erdos176.Cycle.Bound
~~~
