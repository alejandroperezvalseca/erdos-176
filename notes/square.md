# The square bound for discrepancy two

Alejandro Perez-Valseca · 20 December 2026 · [Full paper (PDF)](../output/pdf/goss-square-bound.pdf) · [Finite proof program](../pruebas/square.py) · [Second calculation](../pruebas/square_audit.py)

**Theorem (Goss's conjecture).** For every integer $k\ge2$ and every choice of $k^2$ signs, some arithmetic progression of $k$ terms with positive common difference has absolute sum at least two. Equivalently,

```math
\boxed{N(k,2)\le k^2\qquad (k\ge2).}
```

This is the [conjecture of M. J. Goss, Jr.](https://zenodo.org/records/21430486) about the discrepancy-two part of [Erdős problem 176](https://www.erdosproblems.com/176). The [stripe construction of 12 December 2026](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) gives $N(k,2)\ge k^2$ for $k=2^m-1$, $m\ge2$. Hence equality holds at each of these lengths.

This guide gives a single route through the proof. The linked sections contain the derivations of the inequalities. The proof uses written arguments, finite integer calculations in C++ and Python, and an independently formalized large-length theorem. The Lean results include every even length, [every $2\le k\le195$](../formal/Erdos176/Goss/Through195.lean), the exact values at [63](../formal/Erdos176/Goss/SixtyThree.lean) and [127](../formal/Erdos176/Goss/OneTwentySeven.lean), and [every $k\ge218$](truncation.md). The [finite projection](projection.md#4-integer-comparison) also covers [four divisor families](projection.md#4-integer-comparison), with [improved thresholds for 5 and 7](restore.md). Lean gives [equality at every Mersenne length](../formal/Erdos176/Goss/Mersenne.lean). The table below retains the original partition used in the paper.

## 1. Division into cases

| Lengths | Argument |
|---|---|
| Every even $k$ | [Consecutive windows and periodicity](goss.md#even-lengths) |
| The 100 odd lengths from 3 to 201 and the length 205 | [Positive definite matrices](goss.md) with [recorded pivots](../resultados/goss.txt) |
| $207,211,213,217,225,231,235,241$ | [Column scores](profile.md) |
| The 860 other odd lengths below 1940 | [Short comparison](#3-short-comparison) |
| All $k\ge1940$ | [Centered tests](center.md) and [Lean proof](../formal/Erdos176/Cycle/Bound.lean), or [Section 4 below](#4-an-analytic-tail) |

If $k$ is even and every progression avoids the threshold, the sums all vanish. Two consecutive windows of step one force periodicity with period $k$. The progression of step $k$ starting at zero is then monochromatic, a contradiction.

For odd $k$ every avoiding sum has to be $1$ or $-1$. The matrix proof gives a weighted sum of progression squares minus a diagonal form which is positive on every nonzero vector, yet nonpositive on such a signing. Its two choices of weights are [explicit](goss.md#a-second-choice-of-weights). The proof of positivity uses an integer triangular factor and a diagonally dominant residual.

## 2. Common estimates for the odd lengths from 203

Put $n=k^2$, $p=k+1=2h$ and $q=k-1$. Suppose that $f$ on $[0,n)$ is an avoiding string. The following estimates use only the indicated geometric restrictions on the slots and lengths. We spell out the inputs so that the intermediate cutoffs in the individual notes need not be checked.

**Variance.** In $A_j=[pj,p(q-j))$ each column modulo $p$ has $s_j=q-2j$ signs. Let

```math
F_j(b)=\sum_{\substack{x\in A_j\\x\equiv b\pmod p}}f(x),\qquad
W_j=\sum_b(s_j^2-F_j(b)^2),\qquad W=W_0.
```

Each opposite pair within a column contributes four units, so $W_j$ decreases with $j$. For $s_j\ge2j$, [deleting the exterior rows](kernel.md#6-the-finite-comparison) gives $W_j\ge W-8pjs_j$. We also have $W\le pq^2$.

**A common squared norm.** Use both orientations of all $(k+1)$-term progressions in the square. For each $(a,d)$ with $d\ne0$ and $0\le a,a+kd < n$ let $Z$ be the sum of those $k+1$ signs. Put $e_x=f(x)-F_0(x\bmod p)/q$ in the square, zero outside, and $E_i=e_{a+id}$. The [smoothing construction](kernel.md#2-a-periodic-smoothing) defines a vector $K$ depending on an integer $2\le m\le p/16$. Use

```math
H=Z-\frac23(E_0+E_k)+\frac16(E_{-1}+E_p)-K.
```

For any interval $\ell\le W\le u$, the [upper bound (1)](profile.md#1-three-improvements-to-the-upper-bound) estimates $`\|H\|^2`$. It follows from [complementary steps](kernel.md#3-cancellation-at-complementary-steps) and the [four-slot expansion](kernel.md#4-four-slots). We may choose $m$ separately on each interval because the lower bounds hold for every such $m$.

**Reading the same progressions from the inside.** Let $R$ be reversal and $U_j$ the [centered test](center.md#2-reading-a-progression-from-inside). At $x=a+jd$ it equals $s_jf(x)-F_j(x\bmod p)$ if $x\in A_j$ and $0\le x+kd < n$, and zero otherwise. For $1\le i\le j\le11$ we have $4(j+1)\le p$. The [restored-row estimate](reverse.md#3-restoring-deleted-rows-in-the-correlation-estimate), [same-orientation bound](center.md#4-cross-terms) and [reversal bound](reverse.md#4-pairing-opposite-orientations) give

```math
\begin{aligned}
\langle H,U_j\rangle &\ge
(\sqrt{2pq-4j(p+q)}-p-10/3)W_j-\tfrac23s_jN_j,\\
\|U_j\|^2&=q s_j W_j,\qquad
\langle U_j,U_i\rangle\le s_iW_j\quad(i < j),\\
\langle U_j,RU_i\rangle &\le(1+2i)s_iW_j+
2\lceil ik/(k-i)\rceil s_j W_i .
\end{aligned}
\qquad (1)
```

Here $N_j$ is the [count of missing exterior sites](kernel.md#5-the-remaining-correlation). For any $U'=\sum c_jU_j$ with nonnegative coefficients use $RH=H$ and expand $`\|H-U'-RU'\|^2\ge0`$ to obtain

```math
\|H\|^2\ge 4\langle H,U'\rangle-2\|U'\|^2-2\langle U',RU'\rangle.
\qquad (2)
```

The eight [full column calculations](profile.md) use the inequalities before maximizing the losses over positions and minimizing the correlations over column sums. The other lengths use (1) directly.

A [finite version of the smoothing calculation](smooth.md) gives an alternative upper bound formally proved in Lean. The comparisons below retain the original version from the article.

## 3. Short comparison

We describe the [finite calculation](../pruebas/square.py) for the 860 lengths. Set $s=s_j$, $a=2j+2$, $0\le j\le11$.

1. The [two main columns](twin.md#2-two-diagonal-strings) give $W_j\ge2s^2-a^2-(a+2)^2$. When $r\in\{3,5,7\}$ divides $p$, also use the [odd interlacing inequality](odd.md#1-variance-inside-each-strip) $W_j\ge(p/r)(s^2-r^2a^2)$.
2. Use the paired counts $\sum P(m)\ge T$ from [Section 3 of the column calculation](profile.md#3-converting-the-scores-into-a-lower-bound). These follow from the [two interlaced grids](twin.md#3-counting-inside-the-strip), [parity](reverse.md#1-parity-on-the-two-cycles) and [four shifts](quarter.md#1-keeping-the-two-bounds-on-the-same-pair). Omit this step when $h$ is odd and $3\mid p$.
3. A pair with $m$ disagreements contributes at least $V(m)=2m(2s-m)-2\min(m,a)^2$. Therefore use the additional lower bound

```math
W_j\ge\left\lceil\max(0,T)\min_{1\le m\le s}\frac{V(m)}{P(m)}\right\rceil .
```

Take the smaller result for the two alternatives when $h$ is odd. The minimum need only be taken at $p/2,s$ and, for $4\mid p$, also $p/4$. Indeed $V(m)/m$ is nonincreasing up to the first of these points. Beyond that point $m\ge a$, so $V$ is concave and $P$ is positive and affine between the listed points. The [second calculation](../pruebas/square_audit.py) checks all integers $m$.

Denote the strongest of the applicable lower bounds by $b_j$. Take $c_j=36(12-j)/(1100q)$ in (2). Apply (1), rounding the square root down to a multiple of $10^{-6}$. The [coefficient calculation](../pruebas/reverse.py) clears the denominator $3\cdot10^6(1100q)^2$. Working backwards from $j=11$, if a coefficient of $W_j$ is negative, replace that term by the same coefficient times $W_{j-1}$. The program checks nonnegativity of the resulting coefficients.

Start with $[b_0,pq^2]$. On an integer interval $[\ell,u]$ use $W_j\ge\max(b_j,\ell-8pjs_j)$ in (2). Compare to the upper bound in Section 2. If the lower side is strictly greater, the interval is impossible. Otherwise bisect into disjoint integer intervals. A singleton without a strict inequality fails the test. The resulting 2,830 terminal intervals all give strict inequalities.

## 4. An analytic tail

The [Lean theorem](../formal/Erdos176/Cycle/Bound.lean) already covers $k\ge1940$ by another argument. Here is a direct continuation of the same estimates for odd $k\ge1940$.

First $W\ge k^3/14$. If $3\mid p$ use the interlacing inequality with $j=0,r=3$. For even $h$ use $P(m)\le36m$, $V(m)\ge(2q-4)m$ and $T=3(p^2/2-1-16p)\ge 7k^2/5$. For odd $h$ and $3\nmid p$, the two rows have respectively $P(m)\le2m$, $T\ge k^2/10$ and $P(m)=m$, $T\ge k^2/20$. In all cases the stated bound follows.

Take $m=16$ in the [original upper bound (5)](kernel.md#4-four-slots). There $V=W/q+4\le2W/k$, $L\le V$, $v_*\le p$ and $\sqrt{kq}+\sqrt V+\sqrt{v_*}\le3k$, using $W\le pq^2$ and $V\le pq+4$. Substitution gives

```math
\|H\|^2\le \frac W3+8V+9000k+\frac{kp^2}{32}+8k\sqrt{k+1}< W.
```

Indeed the coefficient of $W$ after division is at most
$1/3+16/k+126000/k^2+14(1+1/k)^2/32+112\sqrt{1+1/k}/k^{3/2}$, which decreases and is below one at $1940$.

For (2) use just $1\le j\le8$ and $c_j=1/(4k)$. The square root in (1) is at least $1.4k$, so the correlation coefficient is at least $0.39k$. Also $N_j\le k^2$ by its formula. We have $\sum_{j=1}^8 W_j\ge8W-288k^2$. The eight same-orientation diagonal terms cost at most $W$ after scaling. All other same-orientation terms cost at most $kW$ each before scaling, and each reversed term costs at most $35kW$ because $\lceil ik/(k-i)\rceil\le9$. Consequently

```math
\|H\|^2\ge \frac{39}{100}(8W-288k^2)
-\frac{16}{3}k^2-W-\frac{288}{k}W>W.
```

For the strict inequality use $k^2\le14W/k$ and $k\ge1940$. This contradiction completes the analytic tail.

## 5. Reproduction

Run these commands from the repository root with Python 3.10 or later. All Python calculations in the proof use the standard library.

~~~sh
python3 pruebas/square.py
python3 pruebas/square_audit.py
python3 pruebas/profile_audit.py
~~~

The first command reads the small-length pivot table and recomputes the two finite comparisons. The other commands reconstruct their bounds with fractions, a separate count of the omitted incidences and a separate enumeration of sign counts. Lean proves the [general matrix criterion](goss.md#a-lean-proof-of-the-matrix-criterion) assuming successful integer factorizations. The pivot table alone does not prove positivity. Rebuild the matrices from the [formulas](goss.md) to check those 101 lengths from scratch.

~~~sh
mkdir -p tmp
g++ -O3 -std=c++17 pruebas/goss.cpp -o tmp/check-goss
python3 pruebas/square.py --matrix tmp/check-goss
~~~

On x86 processors supporting AVX2, the following performs the same integer elimination in tiles with OpenMP.

~~~sh
g++ -O3 -mavx2 -fopenmp -std=c++17 pruebas/goss_avx.cpp -o tmp/check-avx
OMP_NUM_THREADS=3 python3 pruebas/square.py --matrix tmp/check-avx
~~~

For the Lean development use the [pinned version](../formal/lean-toolchain) and run `lake build` in [the formal directory](../formal/Erdos176.lean). The [finite theorem through 39](../formal/Erdos176/Goss/Extended.lean) and [optional extension through 195](../formal/Erdos176/Goss/Through195.lean) use native computation. The [Lean matrix checker](goss.md#running-the-proof-in-lean) computes both factors and checks each pivot and quotient. The large-length theorem uses the standard mathlib axioms.

## 6. An alternative with 109 matrices

We have also checked both reflection blocks from Sections 3 and 4 of the [paper](../output/pdf/goss-square-bound.pdf) at each of the eight lengths treated by the [column calculation](profile.md). The following are the smallest integer pivots in those blocks. Each is positive. They use the [second choice of weights](goss.md#a-second-choice-of-weights) with the same scaling and rounding as in the other matrix checks.

| $k$ | Plus block | Minus block |
|---:|---:|---:|
| 207 | 120,296,650 | 89,442,887 |
| 211 | 115,884,022 | 88,589,197 |
| 213 | 114,003,541 | 88,165,947 |
| 217 | 109,263,222 | 87,343,310 |
| 225 | 98,286,625 | 85,761,298 |
| 231 | 89,551,649 | 84,624,965 |
| 235 | 82,148,656 | 83,898,453 |
| 241 | 71,992,423 | 82,834,900 |

Thus one may replace the eight calculations in Sections 26 and 27 by eight further matrix checks. The short comparison is unchanged. This partitions the 969 odd lengths below 1940 into 109 matrix checks and 860 short comparisons. The [expanded table](../resultados/goss.txt) has one line per length.

~~~sh
python3 pruebas/square.py --alternative
OMP_NUM_THREADS=3 python3 pruebas/square.py --alternative --matrix tmp/check-avx
~~~

The first command reads the table and recomputes the 860 short comparisons. The second rebuilds all 218 blocks and verifies the minima. The portable executable `tmp/check-goss` also works. To repeat only the eight new matrix checks after building the AVX2 executable, run

~~~sh
set -e
for k in 207 211 213 217 225 231 235 241; do
    OMP_NUM_THREADS=3 tmp/check-avx "$k"
done > tmp/eight.txt
awk '$1 > 205' resultados/goss.txt > tmp/eight-recorded.txt
diff -u tmp/eight-recorded.txt tmp/eight.txt
~~~
