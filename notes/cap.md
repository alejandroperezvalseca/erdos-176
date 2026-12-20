# Truncating the cost of a column

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Cycle/Bound.lean) · [Independent checks](../pruebas/cap.py)

**Theorem.** [Goss's conjecture](https://zenodo.org/records/21430486) holds for every $k\ge5769$. For $k\equiv3\pmod4$ it holds from $k\ge5597$. In particular,

```math
N(2^m-1,2)=(2^m-1)^2\qquad (m\ge13)
```

by the [periodic construction](../RESULTS.md#the-counterexample).

The [centered tests](center.md) use the intermediate column estimates below to reduce the threshold to $1940$.

The [grid proof](grid.md) counts errors in individual columns. A column with many errors can be expensive in that count, even though relatively few pairs can use it. We cap both the number of pairs we demand and the number of errors we charge. The cap allows a sharper conversion from errors to variance.

## 1. Charging one step at a time

Suppose an odd length $k\ge7$ admits $k^2$ signs with every $k$-term progression summing to $\pm1$. Write $p=k+1=2h$, $q=k-1$. Use the [stability estimate](stability.md) and its approximating word $w$, with $w_{b+h}=-w_b$ on $\mathbb Z/p\mathbb Z$. The signs in column $b$ are $f(b+tp)$ for $0\le t<q$. Let $m_b$ count disagreements with $w_b$, and put $D=\sum_b m_b$. The square has one additional site at $pq$.

For the energy $B$ of the $(k+1)$-term progressions we have

```math
\sum_b 4m_b(q-m_b)\le2B,\qquad qD\le B+2p,\qquad
B\le k^2\left(\frac{16(L-1)}3+\frac qL\right)
\quad(1\le L\le h).
\qquad (1)
```

The first inequality follows by counting opposite pairs within columns. The interlacing argument gives $|m_b-m_{b+h}|\le2$, and the choice of sign on each pair gives $m_b+m_{b+h}\le q$. Hence $2m_b\le p$.

Define $u_b=\min(4m_b,p)$ and $U=\sum_b u_b$. Then

```math
(3p-8)u_b\le16m_b(q-m_b),\qquad (3p-8)U\le8B.
\qquad (2)
```

For $4m_b\le p$ the first inequality reduces to $4m_b\le p$ after cancelling a positive factor when $m_b>0$. For $4m_b\ge p$ the difference is $(4m_b-p)(3p-8-4m_b)\ge0$. Also $|u_b-u_{b+h}|\le8$. Any set containing exactly one member of each pair $b,b+h$ therefore costs at most $U/2+2p$.

Complete the diagonal $g_i=f(pi)$, $0\le i<k$, to a cyclic word $G$ of length $p$ with one extra sign. Define

```math
\Delta(d)=\#\{i:G_i\ne G_{i-d}\},\qquad
M(S)=\sum_{d\in S}\Delta(d),\qquad T=\sum_d\Delta(d).
```

We have $k^2-1\le2T=p^2-(\sum_i G_i)^2\le p^2$ because $g$ sums to $\pm1$. Use the [grid sets](grid.md#2-selecting-the-positions-to-check)

```math
A=\{d:w_d=w_{2d}\},\quad I=A^c,\quad
C=\{d\in A:2d\in A\},\quad J=A\setminus C.
```

Put $v(d)=\min(2\Delta(d),p)$ and $V=\sum_{d\in I}v(d)$. For fixed $d\in I$, exactly $\Delta(d)/2$ ordered pairs on the cycle satisfy $i-j=d$, $G_i=w_d$ and $G_j=-w_d$. After removing the extra row and column, the first grid test charges every such pair, except for its stated exceptions, to a different error in column $d$ or $2d$ for each of the two roles. Thus

```math
2\Delta(d)\le 4m_d+4m_{2d}+\varepsilon_d,\qquad
\varepsilon_d\ge0,\quad\sum_{d\in I}\varepsilon_d\le36k.
```

Here $4\cdot2k$ comes from the extra row and column, and $4\cdot7k$ from the grid exceptions. Taking the minimum with $p$ gives $v(d)\le u_d+u_{2d}+\varepsilon_d$. The set $I$ contains one member of each half-period pair, and doubling bijects it onto the even residues $E$. For odd $h$, $E$ too contains one member of each pair. Consequently

```math
V\le
\begin{cases}
3U/2+2p+36k& h\text{ even},\\
U+4p+36k& h\text{ odd}.
\end{cases}
\qquad (3)
```

See the proofs of the [variance inequality](../formal/Erdos176/Cap/Price.lean), [single-step count](../formal/Erdos176/Cap/Single.lean) and [total exceptions](../formal/Erdos176/Cap/Charges.lean).

## 2. Even half-period

For any two shifts the three distances $\Delta(x),\Delta(y),\Delta(x+y)$ satisfy all triangle inequalities and have sum at most $2p$. This follows by comparing three signs at each point.

We claim $T\le2V$. Group shifts in quartets separated by $u=h/2$. Exactly two adjacent members belong to $I$. Rotate the quartet so that the four changes in order are $a,b,c,e$, with $a,b$ selected. Put $s=\Delta(u)$. We have

```math
c+e\le\min(a+b+2s,2p-s),\qquad |a-b|\le s\le a+b.
```

Hence $a+b+c+e\le2(\min(2a,p)+\min(2b,p))$. Indeed if both $a,b\le p/2$, use $s\le a+b$ in the first bound. If either is larger, the second gives $a+b+c+e\le2p+2\min(a,b)$, and each entry is at most $p$. Summing gives the [claim](../formal/Erdos176/Cap/Fourth.lean). By (2) and (3),

```math
k^2-1\le2T\le4V\le6U+8p+144k
\quad\Longrightarrow\quad
(3k-5)(k^2-152k-9)\le48B.
\qquad (4)
```

## 3. Odd half-period

We prove the [alternative](../formal/Erdos176/Cap/Dichotomy.lean)

```math
T\le3V\qquad\text{or}\qquad
8T-p^2\le6(2M(I)+M(J)).
\qquad (5)
```

Assume $3V<T$. Write $F=E\cap A$, $a=|F|$, $e=M(E)$, $r=M(F)$ and $i=M(I),j=M(J),c=M(C)$. Since $\Delta(2d)\le v(d)$, we have $e\le V$. Translation by $d\in E$ permutes $E$. Average the triangle inequalities over $t\in E$, using $E+h=E^c$, to obtain

```math
p\Delta(d)\le4e,\qquad p\Delta(d+h)\ge2T-4e.
\qquad (6)
```

Indeed, sum $\Delta(d)\le\Delta(t)+\Delta(t+d)$ and $\Delta(t+d+h)\le\Delta(t)+\Delta(d+h)$ over the $p/2$ even shifts. Now $I$ is the disjoint union of $E\setminus F$ and $F+h$. Therefore

```math
pr\le4ea,\qquad pi\ge p(e-r)+(2T-4e)a.
\qquad (7)
```

Also $2c+r\le2pa$ because doubling is injective on $C$ with image in $F$, and $2\Delta(d)+\Delta(2d)\le2p$.

**Bounding the size of $F$.** Since $3e<T$ and $2T\le p^2$, (6) gives $\Delta(d)\le2p/3$ for $d\in E$. Thus $v(d)\ge3\Delta(d)/2$. It also gives $`p\,v(d+h)\ge4T/3`$. Summing on the two parts of $I$,

```math
2pT>6pV\ge9p(e-r)+8Ta\ge9(p-4a)e+8Ta.
```

The middle expression gives $4a<p$ since $r\le e$. The rightmost bound then gives $9e<2T$. In particular $4e<T$, so (6) improves to $`p\,v(d+h)\ge2T`$. We obtain $pT>3pV\ge6Ta$, or $6a<p$.

**Finishing (5).** Combining (7) with $2c+r\le2pa$ gives

```math
p(c-i)\le a(p^2-2T)+(6a-p)e\le p(p^2-2T)/6.
```

Use $T=i+j+c$ to get the second inequality of (5).

In the first case of (5), equations (2) and (3) give

```math
(3k-5)(k^2-240k-25)\le48B.
\qquad (8)
```

In the second case, for $k\ge900$ we may assume $3\nmid p$ by the [odd-divisor theorem](stability.md#6-an-odd-divisor-removes-the-error-term). The [two grid tests](grid.md#2-selecting-the-positions-to-check) and removal of the extra row and column give $i\le2(D+p)+18k$ and $j\le4(D+p)+18k$. Thus $3k^2\le48D+374k+53$. Using (1),

```math
(k-1)(k^2-125k-18)\le16(B+2p).
\qquad (9)
```

## 4. Numerical thresholds

Insert the upper bound in (1). Each row gives a polynomial which would have to be nonpositive.

| Bound | $L$ | Polynomial | Positive for |
|---|---:|---|---:|
| (4) | 32 | $(48k-268656)k^2+23456k+1440$ | $k\ge5597$ |
| (8) | 33 | $(51k-294213)k^2+37125k+4125$ | $k\ge5769$ |
| (9) | 32 | $(48k-266000)k^2+7200k-1344$ | $k\ge5542$ |

This excludes every odd $k\ge5769$. The [even case](goss.md#even-lengths) completes the proof. The Lean files for [combining the estimates](../formal/Erdos176/Cap/Combined.lean) and [the final contradictions](../formal/Erdos176/Cap/Bound.lean) use integer arithmetic throughout.
