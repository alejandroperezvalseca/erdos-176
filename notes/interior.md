# Counting errors inside each strip

Alejandro Perez-Valseca · [Lean proof](../formal/Erdos176/Interior/Cutoff.lean) · [Independent integer checks](../pruebas/interior.py) · [Full proof guide](square.md)

**Theorem.** Every odd $k\equiv3\pmod4$ with $k\ge894$ and every odd $k\equiv1\pmod4$ with $k\ge1389$ satisfy $N(k,2)\le k^2$. Together with the [even case](goss.md#even-lengths) this proves the bound for all $k\ge1389$. In particular, [the known lower bound](../RESULTS.md#the-counterexample) gives

```math
N(2^m-1,2)=(2^m-1)^2\quad(m\ge10),\qquad N(1023,2)=1\,046\,529 .
```

The [computer-assisted proof](square.md) already gives the same conclusions at every length. The [alternating sum calculation](twist.md) further reduces the cutoff for $k\equiv1\pmod4$ to 1006. This argument extends the range proved in Lean using only `propext`, `Classical.choice` and `Quot.sound`. It uses one diagonal and a projection onto the sum of the [centered tests](center.md). We improve the variance estimate by repeating the [first grid test](grid.md#2-selecting-the-positions-to-check) on the rows retained in each strip.

## 1. Restricting the grid

Use the notation of [the truncated column count](cap.md). Suppose all progressions of odd length $k$ have sums of absolute value one in a square of $k^2$ signs. Write $p=k+1=2h$, $q=k-1$. Keep the **same** reference word $w$ on $\mathbb Z/p\mathbb Z$ for all strips, with $w_{b+h}=-w_b$. For a strip $A_j=[jp,(q-j)p)$ put

```math
a=2j+2,\qquad s=q-2j=p-a,\qquad
m_b=\#\{x\in A_j:x\equiv b\pmod p,\ f(x)\ne w_b\}.
```

We use strips with $4a\le p$. The [mask](../formal/Erdos176/Interior/Mask.lean) equals $f$ on $A_j$ and the prediction $w$ elsewhere. Apply the full-column error count to this function. Thus $u_b=\min(4m_b,p)$ is the truncated cost in the strip, and the strip variance is

```math
W_j=\sum_b 4m_b(s-m_b).
```

Complete the diagonal $f(pi)$, $0\le i < k$, to a cyclic word $G$ of length $p$. Let $\Delta(d)$ count its changes at shift $d$, $T=\sum_d\Delta(d)$, $I=\{d:w_d\ne w_{2d}\}$ and $V=\sum_{d\in I}\min(2\Delta(d),p)$. We have $2T\ge k^2-1$ and $|I|=h$.

For each $d\in I$ select the ordered pairs $i,v$ with $i-v=d\bmod p$ and $G_i=w_d=-G_v$. There are $\Delta(d)/2$ on the whole cycle. Across all steps the completion costs at most $2k$ pairs.

On the original square restrict both indices to $j+3\le i,v < k-j-3$. At fixed $d$ an excluded index can appear at most once. Its sign determines which end it can be, and that end determines the other one. Thus at most $2(j+3)$ further pairs per step are lost. This is the [boundary count](../formal/Erdos176/Interior/Fringe.lean).

The two positions inspected by the first grid test are $pi+(i-v)$ and $pv+2(i-v)$. Both belong to $A_j$. Apart from the [grid exceptions](grid.md#1-the-second-window), at most $k$ in total, a discrepancy occurs at one of these two positions. They lie in columns $d$ and $2d$ respectively, with no repetition for a fixed step and role. Multiplying the count by four and truncating each step at $p$ gives

```math
\begin{aligned}
V &\le\sum_{d\in I}(u_d+u_{2d})+4(2k+k+2(j+3)h)\\
  &\le\sum_{d\in I}(u_d+u_{2d})+(4j+24)p .
\end{aligned}
\qquad (1)
```

Lean applies the grid test to the original signs. It uses the masked function only to [count the discrepancies](../formal/Erdos176/Interior/Count.lean).

## 2. Paying for the two roles together

Each full column has at most $p/2$ errors. The full error counts in paired columns differ by at most two. Deleting $2j$ signs per column gives $2m_b\le p$ and $|m_b-m_{b+h}|\le a$.

If $u=\min(4m,p)$ then $u(4s-u)\le16m(s-m)$. In the saturated case this is $(4m-p)(4s-p-4m)\ge0$, using $4a\le p$. Put $x=u_b$, $y=u_{b+h}$. We have $x\le y+4a$, and both costs are at most $p$. Consequently

```math
\begin{aligned}
&x(4s-x)+y(4s-y)-2(p-2a)(2x+y)\\
&\qquad=x(y+4a-x)+y(2p-x-y)\ge0 .
\end{aligned}
```

Sum over $b\in I$. These $b$ select exactly one member of each pair, and their doubles are distinct. Hence the sum of $2x+y$ is at least the sum in (1). We have proved the [paired estimate](../formal/Erdos176/Interior/Rates.lean)

```math
2W_j\ge(p-2a)\sum_{d\in I}(u_d+u_{2d}).
\qquad (2)
```

## 3. Three variance bounds

For even $h$, $T\le2V$ by the [quarter turns](cap.md#2-even-half-period). For odd $h$ with $3\nmid p$, the [cycle alternative](cap.md#3-odd-half-period) gives $T\le3V$ or $16D\ge k^2-125k-18$, where $D$ counts all errors before deleting rows. When $3\mid p$ and $k\ge900$ the [odd-divisor theorem](stability.md#6-an-odd-divisor-removes-the-error-term) suffices.

In the first two cases $rV\ge k^2-1$ with $r=4,6$ respectively. Therefore [summing the charges](../formal/Erdos176/Interior/Volume.lean) gives

```math
2rW_j\ge(k-4j-3)(k^2-1-r(4j+24)(k+1))
\ge (k-24r-3-(4r+4)j)k^2 .
```

In the last case [at most $2jp$ errors disappear](../formal/Erdos176/Interior/Distance.lean). Since $4m_b(s-m_b)\ge2(p-2a)m_b$,

```math
8W_j\ge(k-4j-3)(k^2-125k-18-32j(k+1))
\ge(k-128-36j)k^2 .
```

The choice of case is independent of $j$. Write each resulting bound as $d W_j\ge(k-A-Cj)k^2$.

## 4. A single projection

Keep $Z$, $U_j$ and $B$ as in [the centered argument](center.md). For $0\le j < M$ put $w_j'=3k+z-28j$. The [correlation estimate](center.md#3-a-lower-bound-in-one-column) gives $8\langle Z,U_j\rangle\ge w_j'W_j$ provided

```math
(11k+8+z-12j)^2\le128(k+1)(k-1-2j).
```

For the parameters below the difference between the right and left sides is at least its value at zero. Indeed $8k+24(8+z)-256\ge144M$. The value at zero is positive and increasing from $k=K$.

Let $U=\sum_{j=0}^{M-1}U_j$. The [squared norm bound](center.md#5-contradiction) gives $`\|U\|^2\le k^2\sum_j W_j`$. Expand $`\|8kZ-3U\|^2\ge0`$ using $`\|Z\|^2=2B`$. Retaining each correlation separately gives the [projection inequality](../formal/Erdos176/Interior/Compare.lean)

```math
\sum_{j=0}^{M-1}(9k+6z-168j)W_j\le128kB .
```

All coefficients on the left are positive. Insert the strip bounds and $3LB\le k^2(16L(L-1)+3(k-1))$ from [stability](stability.md). The following quadratic would have to be nonpositive.

```math
3L\sum_{j=0}^{M-1}(9k+6z-168j)(k-A-Cj)
-128dk(16L(L-1)+3(k-1)).
```

| Case | $K$ | $A$ | $C$ | $d$ | $z$ | $M$ | $L$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Even $h$ | 894 | 99 | 20 | 8 | 272 | 40 | 13 |
| Odd $h$, first alternative | 1389 | 147 | 28 | 12 | 427 | 45 | 16 |
| Odd $h$, second alternative | 1208 | 128 | 36 | 8 | 370 | 31 | 15 |

In powers of $t=k-K$ the quadratics in these three rows are

```math
\begin{aligned}
10\,968t^2+7\,627\,752t+5\,742\,000,\\
14\,832t^2+18\,027\,504t+7\,197\,984,\\
9\,483t^2+10\,668\,120t+3\,403\,248.
\end{aligned}
```

They are positive for every $t\ge0$. This contradiction proves the theorem.

## 5. Reproduction

The Python program reconstructs the quadratics by differences. It also checks the discarded indices on small cycles and enumerates possible error counts on pairs of columns. Lean proves the estimates at every required length, including [the exact threshold at 1023](../formal/Erdos176/Cycle/Bound.lean).

~~~sh
python3 pruebas/interior.py
cd formal
lake build Erdos176.Cycle.Bound
~~~
