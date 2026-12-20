# Averaging the losses at the two ends

Alejandro Perez-Valseca · 20 December 2026 · [Python integer comparison](../pruebas/edges.py) · [Second calculation](../pruebas/edges_audit.py)

**Theorem.** [Goss's bound](https://zenodo.org/records/21430486) holds for every $k\ge226$. The [four-shift argument](quarter.md) covers $k\ge242$. Of the smaller odd lengths in this range, the [two-orientation comparison](reverse.md) already covers $227,229,233,237,239$. Here we prove the remaining three cases $231,235,241$ by a written argument and integer calculations.

## 1. A weighted count in a column

Consider one column of $s$ signs $f_x$ with sum $F$. For $M_x=s-f_xF$ the mass $W'=\sum_x M_x=s^2-F^2$ is divided equally between the two signs. Indeed, if the column has $a$ plus signs and $b$ minus signs, each positive site has mass $2b$ and each negative site has mass $2a$.

For arbitrary nonnegative counts $L_x$ on these sites,

```math
2\sum_x M_x L_x\le W'\left(\max_x L_x+\frac1s\sum_x L_x\right). \qquad (1)
```

If $W'=0$ this is immediate. Otherwise the left side divided by $W'$ is the sum of the two means of $L$ on the sign classes. The larger one is bounded by the maximum and the smaller one by the overall mean.

## 2. Two counts independent of the signs

Keep the notation $p=k+1$, $q=k-1$, $n=k^2$, $A_i=[pi,p(q-i))$, $s_i=q-2i$. As in the [reversal estimate](reverse.md#4-pairing-opposite-orientations), fix $1\le i\le j\le11$. Count pairs $(x,d)$ with $x\in A_j$, $d\ne0$, $0\le x+kd < n$, and set $y=x+(k-i-j)d$.

* On $A_j$ let $L_x$ count the steps for which $y\notin A_i$.
* On $A_i$ let $D_y$ count the pairs giving this $y$ for which $y-kd\notin[0,n)$.

For an array $L$ on $A_j$ set

```math
C_j(L)=\max_{0\le b < p}\left(s_j\max_{x\equiv b} L_x+\sum_{x\equiv b}L_x\right),
```

where the maximum and sum inside the parentheses range over the column of $A_j$ modulo $p$. Define

```math
a_{ij}=\left\lceil\frac{s_i C_j(L)}{s_j}\right\rceil,\qquad
b_{ij}=\left\lceil\frac{s_j C_i(D)}{s_i}\right\rceil .
```

The [reversal estimate](reverse.md#4-pairing-opposite-orientations) starts by ignoring both restrictions, giving at most $s_i W_j$. For the first type of omission it bounds the possible increase by $2s_i M_j(x)$ per pair, and for the second by $2s_j M_i(y)$. Applying (1) on each column gives

```math
\langle U_j,RU_i\rangle\le(s_i+a_{ij})W_j+b_{ij}W_i. \qquad (2)
```

## 3. Checking the three cases

Use (2) in the [two-orientation calculation](reverse.md#5-integer-comparison) with length 11, height 36 and the [full variance interval](quarter.md#3-finite-comparison) divided into at most 8,192 parts. For $231,235$ use the [four-shift estimate](quarter.md#2-a-contribution-from-each-column-pair). For $241$ use the [odd half-period bounds](reverse.md#2-lower-bounds-in-the-strips).

The first program fixes $d$ and adds the relevant intervals of $x$ and $y$. The second fixes a site and solves for the admissible steps. For example, for fixed $y$ the two conditions before testing $y-kd$ are

```math
pj\le y-(k-i-j)d < p(q-j),\qquad 0\le y+(i+j)d < n.
```

The two calculations agree on all 198 pairs of coefficients. The second uses fractions for the final comparison and expands the squares by ordered pairs of slots. With denominators cleared, the minimum differences are positive in all three cases.

~~~sh
python3 pruebas/edges.py
python3 pruebas/edges_audit.py
~~~
