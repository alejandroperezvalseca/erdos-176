# Projecting on both orientations of a progression

Alejandro Perez-Valseca · 21 December 2026 · [Lean proof](../formal/Erdos176/Mirror/Cutoff.lean) · [Rational check](../pruebas/mirror.py) · [Full proof guide](square.md)

**Theorem.** For every $k\ge422$, we have $N(k,2)\le k^2$. For $k\equiv3\pmod4$, the same result holds for $k\ge376$. When $k+1$ has a divisor $3,5,7,11$ the corresponding thresholds on $k$ are $149,215,281,420$.

The proof uses the standard mathlib axioms. It combines the [residual estimate](residual.md) with the [shorter diagonal exclusions](trim.md) and a version of the [two orientations argument](reverse.md#4-pairing-opposite-orientations) that also includes slot zero.

## 1. Two kinds of missing terms

Suppose an avoiding string exists for odd $k$. Use $n=k^2$, $p=k+1$, $q=k-1$ and the strips $A_j=[pj,p(q-j))$. Put $s_j=q-2j$. On the directed progressions $(a,d)$ with $d\ne0$ and $0\le a,a+kd < n$ use the [centered tests](center.md#2-reading-a-progression-from-inside) $U_j$. Write $R$ for reversal, $(a,d)\mapsto(a+kd,-d)$. It is an involution preserving the sum over directed progressions.

Fix $0\le i\le j$ with $4(j+1)\le k+1$. Let $r_i=\max(1,i)$ and take $e_i\ge i$ such that $(k-i)(k+e_i)\ge k^2$. We will prove

```math
\langle U_j,RU_i\rangle
\le (1+2r_i)s_i W_j+2e_i s_j W_i.
\qquad (1)
```

Write $x=a+jd$, $b=i+j$, $g=k-b$ and $y=x+gd$. On the support of $U_j$ we have $x\in A_j$ and $d\in D_x^*$, the nonzero steps with $0\le x+kd < n$. Start by replacing $RU_i$ by $s_i f(y)-F_i(y\bmod p)$ everywhere on this support. Here $F_i$ is the column sum in $A_i$. The [period completion argument](../formal/Erdos176/Center/Periodic.lean) bounds the resulting inner product by $s_i W_j$ since $0 < g\le k$. We must remove two disjoint sets of terms.

**The site $y$ leaves its strip.** At most $r_i$ steps at each $x$ do this. Indeed if $d\ge-j$, then $y\ge j(b+1)$. Otherwise $y=x+kd-bd\ge b(j+1)$. In both cases $y+ig\ge ip$. At the other end apply the same argument to $n-1-x$ and $-d$. Here $n-1-x\ge jp+1$. The first bound gains one unit and the second gives the extra unit when $i\ge1$. At $i=0$ we allow one step at this end as well. Since successive sites are spaced by $g$, at most $r_i$ steps can be lost at either end.

Loss at both ends would force $qg\ge n-2ip$, giving $k\le2ip-bq\le4i$, which is impossible. This proves the [first count](../formal/Erdos176/Mirror/Rim.lean). The removed product has absolute value at most $2s_i|U_j|$. Summing the centered magnitudes over the sites of $A_j$ gives $W_j$, so the cost is at most $2r_i s_iW_j$.

**The site $y$ is in the strip but $y-kd$ is outside the square.** Count by $y$. We have $0\le y-(k-i)d < n$. The interval of these steps including zero contains the $k$ steps satisfying $0\le y-kd < n$. The larger interval has at most $k+e_i$ integer points, since the images of two steps separated by $k+e_i$ would differ by at least $n$. Thus at most $e_i$ steps are [extra](../formal/Erdos176/Mirror/Gaps.lean). Each determines $x$. Charge the product by $2s_j|s_i f(y)-F_i(y\bmod p)|$. Summing over $y$ costs at most $2e_i s_jW_i$ by [reindexing the omitted steps](../formal/Erdos176/Mirror/Omissions.lean). Together the two costs give [(1)](../formal/Erdos176/Mirror/Opposite.lean).

## 2. A weighted sum and its reversal

Use nonnegative weights $v_j$ for $0\le j < M$, with $4M\le k+1$. Define

```math
\lambda_{ji}=
\begin{cases}
2+2r_i & i < j,\\
r_i+e_i-i & i=j,\\
2e_j & i>j,
\end{cases}
\qquad
D_j=2\sum_{i < M}v_i\lambda_{ji}.
```

For $i < j$, add the [same orientation bound](center.md#4-cross-terms) $s_iW_j$ to (1). For $i=j$, use $`\|U_j\|^2=q s_jW_j\le k(k-1-2j)W_j`$ and (1). For the other order use reversal. This gives the [pair bound](../formal/Erdos176/Mirror/Alignment.lean)

```math
\langle U_j,U_i+RU_i\rangle\le k\left[
(k\mathbf 1_{i=j}+\lambda_{ji})W_j+\lambda_{ij}W_i\right].
```

Consequently $T=\sum_{j < M}v_j(U_j+RU_j)$ has [squared norm](../formal/Erdos176/Mirror/Weight.lean)

```math
\|T\|^2\le2k\sum_{j < M}v_j(kv_j+D_j)W_j.
\qquad (2)
```

Let $H=2AZ-\sum_{i < L}u_i(X_i+X_{k-i})$ be the [residual](residual.md#1-an-upper-bound-with-a-cancellation), with $A=\sum_{i < L}u_i$, $u_i\ge0$ and $u_i=0$ for $i\ge L$. Use the sums $P,Q,R_0$ defined there, writing $R_0$ for the scalar overlap to avoid confusion with reversal. Under the slot conditions in that estimate, put $z=\lfloor5k/16\rfloor-8$ and

```math
g_j=A(3k+z-28j)-4q u_j,\qquad
E=qP+4R_0+16AQ.
```

Then $4\langle H,U_j\rangle\ge g_jW_j$ and $`\|H\|^2\le2k^2E`$. As $RH=H$, expanding $`\|BkH-2AT\|^2\ge0`$ for $B>0$ and applying (2) gives the [projection inequality](../formal/Erdos176/Mirror/Project.lean)

```math
A\sum_{j < M} v_j\big(Bg_j-4A(kv_j+D_j)\big)W_j\le B^2 k^3 E.
\qquad (3)
```

## 3. Integer comparison

Fix $K\ge70$ with $288M+560\le31K$ and $2L\le K+1$. Set $e_0=0$ and $e_i=i+1$ for $i>0$. We check $(K-i)(K+e_i)\ge K^2$ for all selected indices. This persists for $k\ge K$ since $e_i\ge i$. Put

```math
\begin{aligned}
c_j&=v_j\left(B[A(53K-144-448j)-64Ku_j]-64A(Kv_j+D_j)\right),\\
E_K&=KP+4R_0+16AQ.
\end{aligned}
```

From $16z\ge5k-144$ and $D_j\ge0$, the coefficient of $W_j$ inside the sum in (3) is at least $kc_j/(16K)$. Also $KE\le kE_K$. Use $c_j\ge0$ and a variance estimate $dK^3W_j\ge k^3w_j$ at each slot. This yields the [necessary inequality](../formal/Erdos176/Mirror/Scale.lean)

```math
A\sum_{j < M}c_jw_j\le16B^2dK^3 E_K.
\qquad (4)
```

Use $u_i=\max(0,L-i)$, $v_i=t\max(0,M-i)$ and $B=100M$. For the first three rows take $w_j$ from the right sides of [(2) and (4) in the strip estimates](trim.md) at $K$. For the divisors use $w_j=K((K-1-2j)^2-4d^2(j+1)^2)$. The [same scaling arguments](residual.md#4-a-single-comparison-at-the-threshold) apply throughout.

The last column is the left side minus the right side of (4). [Lean evaluates the seven comparisons](../formal/Erdos176/Mirror/Rates.lean) and checks all coefficient signs. Each positive excess rules out the corresponding case.

| Case | $K$ | $L$ | $M$ | $t$ | $d$ | Excess |
|---|---:|---:|---:|---:|---:|---:|
| Even $h$ | 386 | 10 | 17 | 30 | 8 | 446211608370550000 |
| Odd $h$, small imbalance | 430 | 11 | 17 | 31 | 9 | 33996785383273167840 |
| Odd $h$, large imbalance | 395 | 11 | 14 | 33 | 60 | 155430783612070146048 |
| $3\mid p$ | 149 | 6 | 11 | 23 | 3 | 28197326685816288 |
| $5\mid p$ | 215 | 8 | 13 | 26 | 5 | 524040007648834560 |
| $7\mid p$ | 281 | 9 | 14 | 29 | 7 | 1702345247855916000 |
| $11\mid p$ | 420 | 10 | 16 | 32 | 11 | 35927416475123712000 |

Here $h=p/2$. The new divisor thresholds include $379,383$ in the class $3\bmod4$ and $425,429$ in the class $1\bmod4$. Thus the [formal cutoffs](../formal/Erdos176/Cycle/Bound.lean) are 376 and 422 respectively. The [Python check](../pruebas/mirror.py) expands the pair contributions as rational numbers before collecting the coefficients. It also checks the two counts by enumerating the actual steps for every odd length from 3 to 47.

~~~sh
python3 pruebas/mirror.py
cd formal
lake build Erdos176.Cycle.Bound
~~~
