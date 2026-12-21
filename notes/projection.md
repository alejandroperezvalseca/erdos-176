# Projecting a finite average onto the centered tests

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Smooth/Cutoff.lean) · [Independent arithmetic](../pruebas/projection.py) · [Whole proof](square.md)

**Theorem.** The bound $N(k,2)\le k^2$ holds for every $k\ge278$, and for $k\equiv3\pmod4$ from $268$. It also holds if $k+1$ has a divisor $3,5,7,11$ from the respective thresholds $149,176,208,276$ on $k$.

The [previous formal proof](mirror.md) covers all $k\ge422$. Here the remaining variance of the full columns enters the new estimate just once, as a linear term. We cancel it using the first two shorter strips. All 125 finite inequalities in this note are checked in the Lean kernel.

## 1. Correlations at the two exterior positions

Suppose an avoiding string exists for odd $k$. We use the notation of the [upper bound](smooth.md), in particular $n=k^2$, $p=k+1$, $q=k-1$. Write

```math
s_j=q-2j,\quad A_j=[pj,p(q-j)),\quad
F_j(b)=\sum_{x\in A_j,\ x\equiv b\bmod p} f(x),\quad
W_j=\sum_b(s_j^2-F_j(b)^2).
```

Let $U_j$ denote the [centered test](mirror.md) reading $x=a+jd$ on a directed progression $(a,d)$. Its value is $u_j(x)=s_j f(x)-F_j(x\bmod p)$ when $x\in A_j$ and $0\le x+kd < n$, and zero otherwise. Here and below $d\ne0$. At each $x$ of the strip there are $q$ admissible steps. They form an interval of $k$ integers with zero deleted. The sum of $|u_j(x)|$ over $x$ is $W_j$, and each absolute value is at most $2s_j$.

Use $R$ for reversal, $H=U_0+RU_0$ and $J=U'+RU'$ with $U'$ the exterior position from [the upper bound](smooth.md#4-four-centered-sites). Take $1\le j$ and $2(j+1)\le k$. The [two endpoints](../formal/Erdos176/Smooth/Indexed.lean) have

```math
\langle U_j,H\rangle\le2qW_j .
```

Indeed they read $x-jd$ and $x+(k-j)d$. Both lie in $A_0$. Apply the centered cross estimate to both shifts. The same completion of the steps gives

```math
|\langle U_j,V_{x+td}\rangle|\le qW_j
```

for any integer $t$, where $V_b=F_0(b)$. The complete sum and the step zero are constant in each column. Only the omitted residue can contribute.

**The early position.** This reads $x-(j+1)d$ when in $A_0$. Let $m_x$ count the missing steps. On the other steps the signs lie in a single progression of length $k$ and step $j+1$. Indeed the indices span at most $k-1$ steps. Extend from the largest site downwards if possible. Otherwise even that site is below $(k-1)(j+1)$, so extending upwards from the smallest site stays below $n$ since $2(j+1)\le k$. The empty set is harmless. Hence the absolute sum of the signs on these steps is at most $1+k-(q-m_x)=2+m_x$ by [completion](../formal/Erdos176/Smooth/Extend.lean).

Add back $V_{x-(j+1)d}$ at every step. The sum of the resulting values of the early position has absolute value at most $q(2+2m_x)$, allowing $q$ for each missing step. Removing the periodic term again costs at most $qW_j$ in the product. Thus [the early contribution](../formal/Erdos176/Smooth/Early.lean) satisfies

```math
\langle U_j,U'\rangle\ge-3qW_j-4qs_j N_j,\quad
N_j=\left\lfloor\frac{\ell_j(\ell_j+1)}{j+1}\right\rfloor,\quad
\ell_j=\max(0,k-(j+1)^2).
```

To see that $\sum_x m_x\le N_j$, note that $|d| < k-j$. At the lower end the number of $d$ with $x < (j+1)d$, multiplied by $j+1$, is at most $\max(0,\ell_j-(x-pj))$. At the upper end reflect $x$ to $n-2-x$ and negate the step. The [two triangular sums](../formal/Erdos176/Smooth/Triangle.lean) give the bound.

**The late position.** It reads $x+(p-j)d$. Since $1\le p-j\le k$, the only possible omitted site is $n-1$, reached at most once per $x$. Including the zero step gives a full progression of length $k$ as $d$ varies. The sign sum without zero therefore has magnitude at most two. The omitted site costs at most $2q$ and removing the periodic term costs $qW_j$ in the product. The [late contribution](../formal/Erdos176/Smooth/Late.lean) is at least $-5qW_j$.

## 2. A lower bound for the square

Use the [finite average](smooth.md) with weights $u_i$ as in Section 4 below, distinct from the centered values $u_j(x)$. Put $A=\sum_i u_i$ and

```math
Y=6AqZ-4AH+AJ-3K,\qquad
w_j=\lfloor\sqrt{128ps_j}\rfloor-8p-16j .
```

The [correlation estimate](../formal/Erdos176/Center/Products.lean) gives $8\langle U_j,Z\rangle\ge w_jW_j$. Also $|\langle U_j,K\rangle|\le2AqW_j$. Combining these estimates with Section 1 gives the [single test inequality](../formal/Erdos176/Smooth/Signal.lean)

```math
4\langle U_j,Y\rangle\ge Aq\big((3w_j-88)W_j-16s_j N_j\big).
\qquad (1)
```

For nonnegative integers $v_j$ with $v_0=0$ write $T_{\ast}=\sum_{j < M}v_j(U_j+RU_j)$. Use $8M\le p$ and $i(i+1)\le k$ for $0 < i < M$. From [both orientations](mirror.md#2-a-weighted-sum-and-its-reversal) we have

```math
\|T_{\ast}\|^2\le2k\sum_{j < M} b_jW_j,\qquad
b_j=v_j\left(kv_j+4\sum_{i < M}(1+\min(i,j))v_i-2(j+1)v_j\right).
```

The coefficient follows by using $e_i=i+1$ for positive $i$ and $e_0=0$. Let $B\ge0$. Since $RY=Y$, the square of $BkY-6AqT_{\ast}$ and (1) give

```math
\begin{aligned}
6A^2q^2\sum_{j < M}(c_jW_j-n_j)&\le B^2 k\|Y\|^2,\\
c_j&=Bv_j(3w_j-88)-12b_j,\\
n_j&=16Bv_js_jN_j .
\end{aligned}
\qquad (2)
```

This is [the projection step](../formal/Erdos176/Smooth/Project.lean). Let $S=6CDA^2q^2$, and write $U+zW$ for $B^2 k$ times the right side of [(6) in the upper bound](smooth.md#4-four-centered-sites) with $W=W_0$ and $E=pq^2-W$. It is affine, so evaluation at $W=0,1$ determines $U,z$. Multiplying (2) by $CD$ gives

```math
S\sum_{j < M}(c_j W_j-n_j)\le U+zW .
\qquad (3)
```

## 3. Eliminating the unknown variance

Deleting $j$ rows at each end of a column changes its sum by at most $2j$. Also $|F_0(b)|+|F_j(b)|\le q+s_j$. The change in the two squares defining the column variance is at most $(q^2-s_j^2)+2j(q+s_j)=8j(q-j)$. Summing gives the [deletion estimate](../formal/Erdos176/Smooth/Deletion.lean)

```math
W_j\ge W-r_j,\qquad r_j=8pj(q-j).
```

Write $a_j\le d W_j$ for any lower bound from the next section, with a common denominator $d>0$. Choose

```math
y_1=Sc_1,\qquad y_2=z-Sc_1,\qquad y_j=0\quad(j\ne1,2).
```

Check $0\le y_j\le Sc_j$. On the part $y_j$ use the deletion estimate. On the part $Sc_j-y_j$ use $a_j/d$. Since $\sum_jy_j=z$, equation (3) implies

```math
\sum_{j < M}\big((Sc_j-y_j)a_j-d(y_jr_j+Sn_j)\big)-dU\le0 .
\qquad (4)
```

All finite checks below give **strictly positive** left sides, a contradiction. Lean proves the [coefficient calculation](../formal/Erdos176/Smooth/Balance.lean) and [the general implication](../formal/Erdos176/Smooth/Compare.lean) separately from the numerical cases.

## 4. Integer comparison

Take $L=32$, $D=1$ and $u_i$ equal to the nearest integer to $100(12/13)^i$. The four quantities $A,P,Q,T$ of [the upper bound](smooth.md#1-two-finite-sums) equal $1202,67316,7155813,11229$. Use $B=100(M-1)$, $v_0=0$ and $v_j=t(M-j)$ for $1\le j < M$.

Let $h=p/2$, $R_j=p-4(j+1)$ and $t_j=\max(3,j+1)$. The [strip bounds](trim.md) give the first three choices for $(a_j,d)$. For even $h$ use the first. For odd $h$ split at absolute alternating sum $p/2$ on the main diagonal, using the light or heavy case. The latter requires $3\nmid p$. The last choice comes from the [cosets of an odd divisor](../formal/Erdos176/Odd/Bundle.lean) $r$ of $p$.

```math
\begin{aligned}
(a_j,d)_{\mathrm{even}}&=(R_jp(p-16t_j-26),8),\\
(a_j,d)_{\mathrm{light}}&=(R_j(p^2-9-(18t_j+27)p),9),\\
(a_j,d)_{\mathrm{heavy}}&=(R_jp(9p-620-200j),60),\\
(a_j,d)_r&=(p(s_j^2-4r^2(j+1)^2),r).
\end{aligned}
```

The [parameter file](../formal/Erdos176/Smooth/Settings.lean) uses three integer Newton steps starting at $11k$ for the square root in $w_j$. It tests the resulting integer and its predecessor by squaring, using zero if both fail. The proof only needs a lower estimate for the root. The independent computation confirms equality to the integer square root at every input.

The following table gives all [strip](../formal/Erdos176/Smooth/Bands.lean) and [divisor](../formal/Erdos176/Smooth/Divisors.lean) comparisons. In each row the smallest left side of (4) occurs at the first length.

| Case | First $k$ | Step | Count | $M$ | $t$ | $C$ | Minimum of (4) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Even | 271 | 4 | 27 | 11 | 33 | 3050 | 1035151992374046551666380800000 |
| Light | 293 | 4 | 33 | 12 | 33 | 3100 | 1789520070470587201722886732800 |
| Heavy | 293 | 4 | 33 | 10 | 36 | 2950 | 3090332800438125232254895411200 |
| 5 | 179 | 5 | 8 | 10 | 30 | 2500 | 84668288063528935527552000000 |
| 7 | 209 | 7 | 11 | 10 | 33 | 2800 | 132845860244420905222029312000 |
| 11 | 285 | 11 | 13 | 11 | 33 | 3100 | 4823754320059902154319502950400 |

For $k\equiv3\pmod4$ this reaches the earlier theorem starting at 376. For $k\equiv1\pmod4$ it reaches the theorem starting at 422. The three intervening lengths below 293 that are at least 278 are $281,285,289$. The corresponding $k+1$ are divisible by $3,11,5$, respectively. The earlier theorem covers multiples of three in $k+1$ already from $149$. Even lengths are immediate. This proves [the stated ranges](../formal/Erdos176/Smooth/Cutoff.lean).

The [masked second test](diagonal.md) sharpens the heavy case by restricting all four observations to the strip. It rules out that case at the fourteen additional lengths from $237$ to $289$ in steps of four whenever $3\nmid p$.

## 5. Reproduction

~~~sh
python3 pruebas/projection.py
cd formal
lake build Erdos176.Smooth.Cutoff
~~~

The [Python check](../pruebas/projection.py) also minimizes the unallocated expression in (3) directly, substituting $\max(a_j/d,W-r_j)$ for $W_j$. This continuous piecewise linear function on $[0,pq^2]$ attains a minimum at an endpoint or a breakpoint $a_j/d+r_j$. All 125 exact rational minima, after multiplication by $d$, agree with the left sides in (4). In total the calculation tests 1,606 candidate points.
