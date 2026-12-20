# Interlacing an odd number of columns inside a strip

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Odd/Special.lean) · [Integer checks](../pruebas/odd.py)

**Theorem.** Suppose $r$ divides $k+1$ and $k\ge K$ for a row of the following table. Then $N(k,2)\le k^2$.

| $r$ | $K$ | $a$ | $L$ | $t$ | Gap |
|---:|---:|---:|---:|---:|---:|
| 3 | 292 | 14 | 23 | 7 | 926995188 |
| 5 | 436 | 13 | 32 | 9 | 6691791552 |
| 7 | 591 | 12 | 36 | 11 | 26997060672 |
| 11 | 941 | 11 | 39 | 13 | 110502870912 |
| 13 | 1132 | 11 | 40 | 15 | 57015544560 |
| 17 | 1542 | 11 | 42 | 17 | 192347843952 |
| 19 | 1760 | 11 | 44 | 18 | 1049844293520 |

The [earlier criterion](stability.md#6-an-odd-divisor-removes-the-error-term) applies to any odd divisor $r>1$ when $k\ge100r^2$. The new ingredient is to use the disagreement within each group of $r$ columns at several positions of a progression.

## 1. Variance inside each strip

Assume a word of $k^2$ signs avoids discrepancy two on every $k$-term progression. Use the notation of the [centered tests](center.md). In particular $p=k+1$, $q=k-1$, $s_j=q-2j$, and $F_j(b)$ is the sum of column $b$ after deleting $j$ rows at each end. Write $W_j=\sum_b(s_j^2-F_j(b)^2)$.

Suppose $p=rd$ with $r\ge3$ odd. Partition the columns into $d$ groups of the form $b,b+d,\ldots,b+(r-1)d$. In each group the total of the full columns has absolute value at most $2r$. Indeed the [interlaced progression](../formal/Erdos176/Stability/Blocks.lean) of step $d$ splits into $r$ blocks of length $k-1$, each extendible on one side to length $k$. Deleting the rows changes the total by at most $2rj$.

For $r$ numbers $y_i$ of absolute value at most $s$,

```math
\left(\sum_i y_i\right)^2+\sum_i(s^2-y_i^2)\ge s^2.
```

The left side is affine in each $y_i$ separately. Moving one coordinate at a time to an endpoint of $[-s,s]$ can only decrease the minimum sought. At the endpoints an odd number of signs has nonzero sum. See the [rounding lemma](../formal/Erdos176/Odd/Round.lean).

Applying it to each group gives the [strip estimate](../formal/Erdos176/Odd/Bundle.lean)

```math
rW_j\ge pH_j(k),\qquad H_j(k)=(k-1-2j)^2-4r^2(j+1)^2. \qquad (1)
```

## 2. A rate for each slot

Work with both orientations of each $(k+1)$-term progression. Let $Z$ be the vector of their sums, with $`\|Z\|^2=2B`$, and let $U_j$ be the centered test at slot $j$. For $k\ge150$ and $12j\le k$,

```math
80\langle Z,U_j\rangle\ge g_j(k)W_j,\qquad
g_j(k)=33k-90-280j. \qquad (2)
```

To see this, put $w=\lfloor33k/10\rfloor-8-28j$. Then $10w\ge g_j(k)$ and $10(8p+w+16j)\le113k-120j$. Both sides of the latter inequality are nonnegative. Now

```math
12800ps_j-(113k-120j)^2
=31k^2-12800+j(1520k-14400j-25600)\ge0.
```

Hence $(8p+w+16j)^2\le128ps_j$. The [single-slot argument](center.md#3-a-lower-bound-in-one-column) gives $8\langle Z,U_j\rangle\ge wW_j$.

Take $U=\sum_{j=0}^{L-1}U_j$, where $12(L-1)\le k$. The [cross term estimate](center.md#4-cross-terms) gives $`\|U\|^2\le q^2\sum_{j<L}W_j`$. Expand $`\|akZ-4U\|^2\ge0`$ and use (2), obtaining

```math
\sum_{j=0}^{L-1} \left(akg_j(k)-160q^2\right) W_j
\le 20a^2k^2B. \qquad (3)
```

The [integer proof](../formal/Erdos176/Odd/Rates.lean) keeps the rate inside the sum.

## 3. Checking a whole range at its lower end

Let $k\ge K\ge150$, $12(L-1)\le K$, $1\le t\le(K+1)/2$ and $a>0$. Put $A_j(K)=a g_j(K)-160K$ and assume $A_{L-1}(K)\ge0$. The coefficient of $W_j$ in (3) is at least $k^2A_j(K)/K$, by $q\le k$ and $g_j(k)/k\ge g_j(K)/K$. Similarly $H_j(k)/k^2\ge H_j(K)/K^2$.

Consequently (1) gives $rW_j\ge k^3 H_j(K)/K^2$. If $H_j(k)$ is negative the inequality follows directly from $W_j\ge0$. Combining (3) with the [stability estimate](stability.md),

```math
3tKB\le k^3\left(16t(t-1)+3K\right),
```

forces the following integer to be nonpositive,

```math
3t\sum_{j=0}^{L-1} A_j(K)H_j(K)
-20ra^2K^2\left(16t(t-1)+3K\right).
```

This is exactly the gap in the table. Every row has positive gap. The [comparison](../formal/Erdos176/Odd/Scale.lean) and [contradiction](../formal/Erdos176/Odd/Cutoff.lean) are formalized in Lean, and each row is evaluated by kernel reduction.
