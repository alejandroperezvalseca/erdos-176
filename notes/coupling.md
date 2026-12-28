# Using the first shift to bound the endpoint term

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Coupling/Cutoff.lean) · [Arithmetic check](../pruebas/coupling.py) · [Proof guide](square.md)

**Theorem.** For $k\ge202$, and also at $159$ and $181$, one has $N(k,2)\le k^2$. The [reduction](../formal/Erdos176/Coupling/Reduction.lean) leaves just nine lengths above 157 for the matrix test. The proof of this reduction uses the three standard mathlib axioms.

The [previous argument](truncation.md) starts at 218. The change here is to keep track of the correlation at the first positive slot when estimating the endpoint term of a square. We can then cancel the unknown variance of the full columns with a single shorter strip.

## 1. Moving the reading

Suppose an avoiding string exists for odd $k$. We use the notation of the [centered tests](projection.md#1-correlations-at-the-two-exterior-positions) and [restored rows](restore.md). Put $p=k+1$, $q=k-1$, $s_j=q-2j$, $A_j=[pj,p(q-j))$. Write $F_j(b)$ for the sum in the column $b$ of the strip $A_j$. Define

```math
W_j=\sum_b(s_j^2-F_j(b)^2),\quad M_j(x)=s_j-f(x)F_j(x\bmod p),\quad
E_j=\langle U_j,Z\rangle.
```

The sum of $M_j$ on $A_j$ is $W_j$. At a site $x$ put $T_x=f(x)\sum_d Z(x,d)$, summing over nonzero steps with both endpoints in the square. We have $0\le T_x\le q$. Since $Z$ is even and $Z-f(x)$ is a sign, $Z^2=2f(x)Z$. Thus $\sum_x T_x$ is [exactly](../formal/Erdos176/Coupling/Sum.lean) the energy $\mathcal B$ of the unoriented $(k+1)$-term progressions.

In particular $E_0=\sum_{A_0} M_0 T_x$. On the smaller strip $M_0\le M_j+4j$, since $|F_0-F_j|\le2j$. Moving from the first slot to slot $j$ costs at most $2j$ per unit of weight. Thus

```math
\sum_{x\in A_j}M_0(x)T_x\le E_j+2jW_j+4j\mathcal B .
```

To bound the cost of the missing sites, sum $M_0$ over the retained part of a column. Twice this sum is $2s_j q-2F_jF_0$. Using $(F_j-F_0)^2\ge0$ and summing over $b$ gives [the lower bound](../formal/Erdos176/Coupling/Weight.lean)

```math
2\sum_{x\in A_j}M_0(x)\ge W_0+W_j-4pj^2 .
```

Bound $T_x$ by $q$ on the complement in $A_0$. Adding the two contributions proves the [transfer inequality](../formal/Erdos176/Coupling/Shift.lean)

```math
2E_0\le2E_j+qW_0-(q-4j)W_j+4pqj^2+8j\mathcal B .
\qquad (1)
```

## 2. A smaller endpoint coefficient

Use the vectors $Z,H,J,K$ and the function $\mathcal A(W)$ on the right of [(6) for the finite average](smooth.md#4-four-centered-sites), taking $E=pq^2-W$. Write $W=W_0$. With $A=\sum_i u_i$, take

```math
Y=6AqZ-3AH+AJ-3K .
```

The [new expansion](../formal/Erdos176/Coupling/Expansion.lean) uses the same component estimates. It gives

```math
CD\|Y\|^2\le\mathcal A(W)-CDA^2 q\big((14q+90)W-12\langle Z,H\rangle\big).
\qquad (2)
```

Indeed the coefficient of $`\|H\|^2`$ decreases by $7A^2$ and the two cross-term bounds with $K,J$ save another $48A^2 q W$ in total. The initial reading remains, since $\langle Z,H\rangle=2E_0$.

For $1\le j < M$ use the [strengths and costs](restore.md) $w_j,b_j$ and the [boundary counts](projection.md#1-correlations-at-the-two-exterior-positions) $N_j$. Define $e_j=8E_j-w_jW_j\ge0$. The coefficient of $H$ has decreased by $A$, so the [lower estimate](../formal/Erdos176/Coupling/Reading.lean) becomes

```math
4\langle U_j,Y\rangle\ge Aq\big((3w_j-80)W_j-16s_jN_j+3e_j\big).
```

Take the [same weighted square](projection.md#2-a-lower-bound-for-the-square), with $v_0=0$ and $Bk\le6qv_1$. Put

```math
S=6CDA^2q^2,\quad F=B^2 kCDA^2,\qquad
\begin{aligned}
c_j&=S\big(Bv_j(3w_j-80)-12b_j\big)
  +\mathbf{1}_{j=1}\,3Fq(4(q-4)-w_1),\\
n_j&=16SBv_js_jN_j .
\end{aligned}
```

Apply (1) with $j=1$ in (2). The excess $3Fqe_1$ is [absorbed](../formal/Erdos176/Coupling/Cancel.lean) by $3SBv_1e_1$ in the lower estimate. By [stability](../formal/Erdos176/Stability/Energy.lean) with six slots, $\mathcal B\le B_\ast=\lfloor k^2(480+3q)/18\rfloor$. Define $U,Z_\ast$ by the affine identity

```math
U+Z_*W=B^2k\mathcal A(W)-Fq\big((2q+90)W-48pq-96B_*\big).
```

This gives the [combined bound](../formal/Erdos176/Coupling/Bound.lean)

```math
\sum_{j < M}(c_j W_j-n_j)\le U+Z_* W .
\qquad (3)
```

## 3. Paying for the initial variance

Write $s=q-2$. In each column let $x=F_0(b)$ and $y=F_1(b)$. For any $a\ge2$,

```math
\begin{aligned}
&2\big((a-2)(s^2-y^2)+2(s+a)^2-a((s+2)^2-x^2)\big)\\
&\qquad=(2y-a(y-x))^2+a(a-2)(4-(y-x)^2)\ge0.
\end{aligned}
```

The [summed inequality](../formal/Erdos176/Coupling/Shrink.lean) reads $aW\le(a-2)W_1+2p(s+a)^2$. Use $a=s$, $Z_\ast\ge0$ and write $d W_j\ge L_j$ for the relevant variance bound. If $d>0$ and every $`\gamma_j=ac_j-\mathbf{1}_{j=1}Z_\ast(a-2)`$ is nonnegative, (3) implies

```math
\sum_{j < M}\gamma_j L_j\le d\left(a\left(U+\sum_{j < M} n_j\right)+2Z_*p(s+a)^2\right).
\qquad (4)
```

## 4. Integer checks

Use the [32 weights](projection.md#4-integer-comparison), $B=100(M-1)$, $v_j=t(M-j)$ for $1\le j < M$, and $D=1$. The Lean kernel verifies the signs of the coefficients and the **strict reverse** of (4) in each of the [thirteen tests](../formal/Erdos176/Coupling/Cases.lean).

| $k$ | Variance bound | $M$ | $t$ | $C$ |
|---|---|---:|---:|---:|
|159|Divisor 5|10|32|2550|
|181|Divisor 7|10|33|2900|
|205|Main diagonal|11|33|3000|
|205|Shifted diagonal|11|33|2950|
|205|Both light|9|36|2900|
|207|Four shifts|10|35|2900|
|211|Four shifts|10|35|2950|
|213|Main or shifted diagonal|11|34|3050|
|213, 217|Both light|10|35|3000|
|217|Main diagonal|11|34|3100|
|217|Shifted diagonal|11|34|3050|

The [four-shift bound](quartets.md) handles even half-periods. For odd half-periods we use the [two interlaced diagonals](interlace.md) and [two truncations](truncation.md). The other odd lengths between 202 and 217 have $3\mid k+1$. The independent arithmetic check minimizes the piecewise linear difference in (3) directly as a function of $W$, using exact fractions. It also checks the column identity on 16,548 inputs.

~~~sh
python3 pruebas/coupling.py
cd formal
lake build Erdos176.Coupling.Reduction
~~~
