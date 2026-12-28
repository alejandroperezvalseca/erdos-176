# Two interlaced diagonals and weighted tests

Alejandro Perez-Valseca · 20 December 2026 · [Python integer comparison](../pruebas/twin.py) · [Second calculation](../pruebas/twin_audit.py)

**Theorem.** [Goss's bound](https://zenodo.org/records/21430486) holds for every $k\ge818$. For $k\equiv3\pmod4$ it holds from $k\ge679$. Consequently the [periodic construction](../RESULTS.md#the-counterexample) gives

```math
N(2^m-1,2)=(2^m-1)^2\qquad (m\ge10).
```

In particular $N(1023,2)=1\,046\,529$. The [earlier theorem](center.md) supplies $k\ge1940$. We prove the remaining finite assertions by comparing two integer bounds for the same sum of squares. The expensive sign enumeration suggested by the definition of $N$ is unnecessary.

## 1. An upper bound with decreasing weights

Suppose an odd $31\le k < 1940$ admits a string $f$ of signs on $[0,n)$, $n=k^2$, whose every $k$-term progression sums to a sign. Let $p=k+1=2h$, $q=k-1$, $t=kq$. All intervals of positions in this note are integer intervals.

On progressions $(a,d)$ with $d>0$ and $0\le a\le a+kd < n$, let $X_i=f(a+id)$, $Z=\sum_{i=0}^kX_i$, $B=\langle Z,Z\rangle$. Write

```math
T_{ij}=\langle X_i,X_j\rangle+\langle X_{k-i},X_{k-j}\rangle,\quad
H_i=T_{0i},\quad b_i=\langle Z,X_i+X_{k-i}\rangle.
```

By the [endpoint identities](stability.md#2-a-correlation-at-the-ends), $b_0=B$, $T_{ii}=nq$, $-2n\le H_i\le0$ for $i>0$. Also $H_k=k-n=-t$ since the $k$ columns modulo $k$ have sums $\pm1$.

Use the $t$ boundary progressions obtained by taking both the original and the reversed word, $1\le d\le q$ and $0\le a < d$. Denote their slots by $Y_i$ for $0\le i\le q$, and put $S=\sum Y_i$, $e_i=t-\langle S,Y_i\rangle\ge0$. Every coordinate of $S$ is a sign. Shifting the start by $d$ removes the first $d$ terms and adds the last $d$ in each orientation. Pairing the added terms with their reversals gives

```math
\begin{aligned}
T_{i+1,j+1}-T_{ij}
  &=\langle Y_{q-i},Y_{q-j}\rangle-\langle Y_i,Y_j\rangle,\\
b_{i+1}-b_i
  &= H_{i+1}-H_{k-i}+\langle S,Y_{q-i}-Y_i\rangle .
\end{aligned}
```

The second identity follows by separating the first slot in $ZX_{i+1}$ and the last in $ZX_i$ as in the [neighbouring-slot calculation](stability.md#3-comparing-neighbouring-slots). Thus, for $i>0$,

```math
b_i\ge B+\sum_{s=1}^i H_s+t-2ti+\sum_{r=0}^{i-1}e_r.
```

The first difference is at most $e_i+e_j$ since $1-Y_iY_j\le(1-SY_i)+(1-SY_j)$ pointwise. It is also at most $2t$.

For $1\le L\le h$ take $a_i=L-i$ on $0\le i < L$, $A=\sum a_i$, $D_s=\sum_{i\ge s}a_i$, $C_s=\sum_{i\ge s}a_i a_{i-s}$, and

```math
P=\sum a_i^2,\quad Q=\sum i a_i,\quad R=\sum_{s=1}^{L-1}D_s^2,\quad
X=\sum a_i(X_i+X_{k-i}).
```

In the expansion of $`\|X\|^2`$ the near terms $T_{ij}$ start at $H_{|i-j|}$. Summing their increases costs at most

```math
\sum_{i,j}a_i a_j\sum_{l=1}^{\min(i,j)}(e_{i-l}+e_{j-l})
\le 2A\sum_{r=0}^{L-2}D_{r+1}e_r.
```

For the far terms $T_{i,k-j}$ start at $H_{k-i-j}$, using reflection to shift just $\min(i,j)$ times. Keep $H_k=-t$ at $(0,0)$ and bound the other starting values by zero. The increases cost at most $2tR$.

Expand $0\le\|AZ-X\|^2$. The terms in $e_r$ cancel with the lower bound for $b_i$. Each $H_s$ with $1\le s < L$ has coefficient $2(C_s-AD_s)\le0$, so use $H_s\ge-2n$. Since $\sum_{s>0}C_s=(A^2-P)/2$ and $\sum_{s>0}D_s=Q$, the result is

```math
A^2B\le nqP+4(n+t)AQ+2tR-2n(A^2-P)-t\big(a_0^2+2A(A-a_0)\big).
\qquad (1)
```

## 2. Two diagonal strings

Fix $j$ with $4(j+1)\le p$. Use the strip $A_j=[jp,(q-j)p)$ with $s=q-2j$ signs per column modulo $p$. As in the [centered proof](center.md), write $F_j(b)$ for their sum and $W_j=\sum_b(s^2-F_j(b)^2)$.

Use both base residues $b=0,h$. The main string $g_i^0=f(pi)$, $0\le i\le q$, has sum $\pm1$. The sum of $g_i^h=f(h+pi)$, $0\le i < q$, has absolute value at most four, by [interlacing](stability.md#5-extra-positions). In particular

```math
W_j\ge 2s^2-(2+2j)^2-(4+2j)^2.
```

Complete the strings to cyclic words $G^0,G^h$ of length $p$, with sums zero and of absolute value at most two respectively. This needs one extra sign in the first string and two in the second. Let

```math
\Delta(d)=\tfrac12\sum_{b\in\{0,h\}}\#\{i:G^b_i\ne G^b_{i-d}\},
\qquad T=\sum_d\Delta(d)\ge (p^2-2)/2.
```

Choose a reference word $w$ on the residues, with $w_{c+h}=-w_c$, minimizing the number of discrepancies on each pair of strip columns. Let $m_c$ count discrepancies in column $c$ of this strip, $M_c=m_c+m_{c+h}$, $u_c=\min(2M_c,p)$. Both $M_c$ and $u_c$ are indexed modulo $h$. Set $D=\sum_{c < h}M_c$ and $U=\sum_{c < h}u_c$. The choice of $w$ can depend on $j$.

Use the [two grid tests](grid.md#2-selecting-the-positions-to-check) with the same sets of steps

```math
I=\{d:w_d\ne w_{2d}\},\qquad J=\{d:d\notin I,\ 2d\in I\}.
```

Write $i_\ast= \sum_{d\in I}\Delta(d)$, $j_\ast=\sum_{d\in J}\Delta(d)$ and $V=\sum_{d\in I}\min(2\Delta(d),p)$. The [cycle inequalities](cap.md#2-even-half-period) apply to this averaged distance. Indeed all the triangle, perimeter, nonnegativity and total bounds used there are linear before truncation, so they hold for the average. Apply the argument to $\Delta$ itself, truncating only after averaging. We obtain

```math
\begin{aligned}
h\text{ even}:&\quad T\le2V,\\
h\text{ odd}:&\quad T\le3V\quad\text{or}\quad 8T-p^2\le6(2i_*+j_*).
\end{aligned}
\qquad (2)
```

## 3. Counting inside the strip

For a fixed step residue $d$ select ordered pairs $(i,v)$ in each cycle with $i-v=d\bmod p$, $G_i^b=w_{b+d}$ and $G_v^b=-w_{b+d}$. There are exactly $\Delta(d)$ selected pairs in total, since each cycle has equally many changes in the two directions.

On the original indices put $L_0=q$, $L_h=q-1$ and $H_{iv}^b=f(b+ki+v)$ for $0\le i,v\le L_b$. Each row and column has absolute sum at most one for $b=0$ and two for $b=h$. For the latter, extend a row by one sign on the right. Extend a column forward if $h+v < k$, backward otherwise.

For a pair of different indices let $z_l=f(b+pv+l(i-v))$. The [grid lemma](grid.md#1-the-second-window) uses the nonnegative quantity

```math
(g_i^b-g_v^b)(H_{vi}^b-H_{iv}^b).
```

For opposite diagonal signs, a zero value forces the window from $z_2$ through $z_p$ to sum to $g_i^b$. A value of four permits at most one of the two orders to fail. Indeed in this case both window sums equal the same interior sum $\sum_{l=1}^k z_l$. By summing the displayed quantity over the square, the two ordered totals are at most $4k$ and $8q$. Each unordered pair with value four contributes eight. Hence at most $k/2+q$ ordered pairs fail across both grids.

For $I$ use $a=1$, and for $J$ use $a=3$. Require

```math
j+a\le i\le L_b-j-a,\qquad j\le v\le L_b-j.
```

At a fixed step residue any index outside $[j,L_b-j]$ can occur in at most one selected pair, since the two roles require opposite signs. The two grids together lose at most $4j+3$ such pairs, plus at most $4a$ from restricting $i$ further. Both step sets have size at most $h$. Including the exceptional windows gives total allowances

```math
E_I=(2j+5)p,\qquad E_J=(2j+9)p.
```

Indeed $(4j+3+4a)h+k/2+q$ is less than the respective allowance. The sites $z_l$ for $1\le l\le a+1$ lie strictly between the two diagonal positions, and $z_{p+l}$ for $1\le l\le a$ fit because $i$ has the extra margin $a$. All these sites belong to $A_j$, including when $b=0$ and $v=q-j$.

If the window of length $k$ starting at $z_l$ has sum $\sigma$ and $z_{k+l}=\sigma$, shifting it forces $z_l=\sigma$ and preserves the sum. Here $\sigma=w_{b+d}$. Thus for $I$ a discrepancy occurs at $z_{p+1}$ or $z_2$. For $J$ a discrepancy occurs at one of $z_{p+1},z_{p+2},z_4$ or the site chosen from $z_3,z_{p+3}$ by the [second test](grid.md#2-selecting-the-positions-to-check). The identity $w_{h+c}=-w_c$ makes the same choices of roles valid for both grids.

For fixed $b$, step residue and role, a site identifies the ordered pair. If signed steps differ by $mp$, equality of the sites forces the two $i$ indices to differ by $(p-l)m$ at an early site or the two $v$ indices by $-(p+l)m$ at a late site. The indicated ranges preclude a nonzero $m$. Therefore, with $\sum_{d\in I}\epsilon_d\le E_I$,

```math
\Delta(d)\le M_d+M_{2d}+\epsilon_d\qquad(d\in I).
```

Truncation gives $\min(2\Delta(d),p)\le u_d+u_{2d}+2\epsilon_d$. The steps in $I$ project bijectively modulo $h$. Their doubles modulo $h$ occur at most twice for even $h$ and once for odd $h$. Thus

```math
V\le\begin{cases}3U+2E_I& h\text{ even},\\2U+2E_I& h\text{ odd}.\end{cases}
\qquad (3)
```

For odd $h$ with $3\nmid p$, multiplication by each of $1,2,3,4$ is invertible modulo $h$ and $J$ contains at most one of $d,d+h$. Summing each role of the two tests consequently gives

```math
2i_*+j_*\le 8D+2E_I+E_J.
\qquad (4)
```

## 4. Converting the count to variance

On each paired column put $M=M_c$, $\delta=m_c-m_{c+h}$, $a=2(j+1)$. By optimality $M\le s$. Also $|\delta|\le a$ because the two full column sums add to at most four in absolute value by interlacing, and cutting the strip removes $4j$ signs in total. The paired contribution to $W_j$ is

```math
4m_c(s-m_c)+4m_{c+h}(s-m_{c+h})=2M(2s-M)-2\delta^2.
```

For $0 < M\le b$ with $a\le b$ we have $M+\delta^2/M\le b+a^2/b$. Indeed $|\delta|\le\min(a,M)$ and $x+a^2/x$ is increasing for $x\ge a$. Taking $b=s$ gives a bound in terms of $D$. Taking $b=h$ for $M\le h$ and using monotonicity of $M(2s-M)$ up to $s$ for larger $M$ gives one in terms of $U$. Here $a\le h\le s$. Summing,

```math
W_j\ge\left(2s-h-\frac{8(j+1)^2}{p}\right)U,\qquad
W_j\ge\left(2s-\frac{8(j+1)^2}{s}\right)D.
\qquad (5)
```

Take $T_0=(p^2-2)/2$. For even $h$ equations (2) and (3) give $3U\ge T_0/2-2E_I$. For odd $h$ and $3\nmid p$, (2)–(4) give at least one of

```math
2U\ge T_0/3-2E_I,\qquad 8D\ge(8T_0-p^2)/6-2E_I-E_J.
```

Use the smaller of the two resulting lower bounds in the latter case. The counts are integers, so we may round up before applying (5). In all cases we retain the bound from the two individual columns in Section 2. For any odd $r>1$ dividing $p$, we can also use the [interlaced estimate](odd.md)

```math
W_j\ge\frac{p}{r}\left(s^2-4r^2(j+1)^2\right).
```

The function `lower` returns the largest applicable bound. It omits the cyclic tests for odd $h$ with $3\mid p$.

## 5. Projection and finite comparison

Now use **both orientations** of each progression, so the squared norm of $Z$ is $2B$. The [centered tests](center.md#3-a-lower-bound-in-one-column) $U_j$ on the strips satisfy, for $i < j$ and $s_j=q-2j$,

```math
\begin{aligned}
\langle Z,U_j\rangle&\ge(\sqrt{2ps_j}-p-2j)W_j,\\
\langle U_j,U_j\rangle&=q s_j W_j,\qquad
\langle U_i,U_j\rangle\le s_i W_j.
\end{aligned}
```

To recall their definition, use $x=a+jd$. The test equals $s_j f(x)-F_j(x\bmod p)$ when $x\in A_j$ and $0\le x+kd < n$, and is zero otherwise. The [cross term estimate](center.md#4-cross-terms) uses the nesting of the strips.

For nonnegative coefficients $c_j$ expand the squared norm of $Z-\sum c_j U_j$ to get

```math
2B\ge\sum_j c_j\left(2\left(\sqrt{2ps_j}-p-2j-\sum_{i < j} s_i c_i\right)-q s_j c_j\right)W_j.
\qquad (6)
```

The finite calculation uses scale $R_0=10^6$ and integers $P_0=0$,

```math
\begin{aligned}
v_j&=\lfloor\sqrt{2ps_j R_0^2}\rfloor-(p+2j)R_0-P_j,\\
m_j&=\lfloor v_j/s_j\rfloor,\quad c_j=m_j/(qR_0),\\
P_{j+1}&=P_j+\lceil s_jm_j/q\rceil .
\end{aligned}
```

Stop before the first nonpositive $m_j$ or when $4(j+1)>p$. Since $P_j\ge R_0\sum_{i < j}s_i c_i$, equation (6) implies

```math
2q R_0^2B\ge\sum_j m_j(2v_j-s_jm_j)W_j.
```

All retained coefficients are positive. Compare the right side using Section 4 with the smallest integer upper bound in (1) for $1\le L\le 1+\lfloor\sqrt k\rfloor$. A strictly positive excess proves the desired contradiction.

~~~sh
python3 pruebas/twin.py
python3 pruebas/twin_audit.py
~~~

For odd $31\le k <1940$ the last inconclusive length is $675$ when $h$ is even and $817$ when $h$ is odd. The [second program](../pruebas/twin_audit.py) recomputes all 955 comparisons with fractions and tests the cyclic counts, boundary cases and role assignments separately. Combining these finite comparisons with the [even case](goss.md#even-lengths) and the [Lean theorem from 1940](../formal/Erdos176/Cycle/Bound.lean) proves the stated ranges.
