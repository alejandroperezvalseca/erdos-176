# A quartic weight for fixed-length arithmetic progressions

Alejandro Perez-Valseca · 20 December 2026 · [Lean 4 proof](../formal/Erdos176/Quartic/Bound.lean) · [Exact algebra checks](../pruebas/quartic.py)

**Theorem.** For every integer $k\ge3$,

```math
N(k,2)\le\left\lceil\frac{9(k^2-1)}5\right\rceil-1.
```

More generally let $q=k-1$, let $b$ be a real number with $0\le b<k$, and let $n$ be an integer with

```math
5n\ge 9q\left(1+\frac{kq}{k-b}\right).
```

Every string of $n-1$ signs contains a $k$-term arithmetic progression with positive step and squared sum greater than $b$. Setting $b=1$ gives the displayed theorem. Setting $b=k-1$ gives a cubic bound at the square-root threshold.

The starting point is [the weighted second moment of 73is37backwards](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md). The earlier [interval argument](../notas/cotas.md) uses the product of the two margins as its weight. Here a quartic weight puts relatively more mass on long progressions. A single pair of slots can give a negative contribution. **Grouping all pairs with the same separation** restores the sum of squares.

## 1. The weighted second moment

Write $f(1),\ldots,f(n-1)$ for the signs. For positive starting point $a$ and positive step $d$ with $a+qd<n$, put

```math
S(a,d)=\sum_{i=0}^q f(a+id),\qquad
w(a,b)=ab\big[n^2+(n-a)(n-b)\big].
```

The second argument of $w$ is a margin. Extend $w$ by zero if either argument is nonpositive. Write

```math
W=\sum_{a,d} w(a,n-a-qd),\qquad T=\sum_{a=1}^{n-1} w(a,n-a).
```

We prove two estimates,

```math
\begin{aligned}
\sum_{a,d}w(a,n-a-qd)S(a,d)^2 &\ge kW-\tfrac12 kqT, \qquad (1)\\
9q(2W+T)&>5nT. \qquad (2)
\end{aligned}
```

If all squared sums were at most $b$, (1) would give $2(k-b)W\le kqT$. In view of (2) and $T>0$ this contradicts the hypothesis on $n$.

## 2. Grouping by separation

Fix $1\le r\le q$. On a residue class modulo $r$, for $x\le y$ set $D=(y-x)/r$ and define a symmetric kernel by

```math
H(x,y)=\sum_{i=0}^{q-r}w\big(x-iD,\; n-x-(q-i)D\big).
```

Here $x$ and $y$ occupy slots $i$ and $i+r$ in the progression. We will show that

```math
H(x,y)-H(x-r,y)-H(x,y+r)+H(x-r,y+r)\ge0. \qquad (3)
```

For integer points, $H$ vanishes if $x\le0$ or $y\ge n$. Therefore telescoping (3) expresses $H(x,y)$ as the sum of the mixed differences for all intervals in this class containing $x$ and $y$. Its quadratic form is a sum of the squares of the sign sums over those intervals, with the mixed differences as coefficients.

Summing the nonnegative forms over the classes gives

```math
(q+1-r)T+
2\sum_{a,d} w(a,n-a-qd)
\sum_{i=0}^{q-r} f(a+id)f(a+(i+r)d)\ge0.
```

Summing over $r$ proves (1) by expanding $S^2$.

## 3. A local polynomial inequality

Allow real endpoints and extend the interval a distance $ru$ leftwards and $rv$ rightwards. Under this change $D$ increases by $u+v$. At any current position write

```math
a_i=x-iD,\quad b_i=n-x-(q-i)D,\quad
U_i=i(i+r),\quad V_i=(q-i)(q-i-r),\quad C_i=q^2-U_i-V_i.
```

The left extension decreases the two margins at rates $i+r,q-i-r$, the right extension at rates $i,q-i$. Wherever both margins are positive, the mixed derivative of that summand is

```math
M_i=C_i\big[n^2+(n-2a_i)(n-2b_i)\big]
-2U_i b_i(n-b_i)-2V_i a_i(n-a_i).
```

We claim that the sum of $M_i$ over the active slots, those with both margins positive, is nonnegative.

The empty case is immediate. Otherwise the active slots are consecutive. Write them as $i=l+j$ for $0\le j\le m$, so that $p=q-r-l-m$ slots follow the active ones. Let $A$ be the smallest active left margin and $B$ the smallest active right margin. Then

```math
q=l+m+p+r,\qquad
a_{l+j}=A+(m-j)D,\quad b_{l+j}=B+jD,\quad n=A+B+(q+m)D.
```

If $p>0$, the next left margin is nonpositive, so $A\le D$. Similarly $l>0$ implies $B\le D$. Define

```math
E(p,A,B)=p^2(D-A)\big[2B+(2p+3m+2r)D\big].
```

Both $E(p,A,B)$ and $E(l,B,A)$ are nonnegative. Substitution gives the following polynomial certificate,

```math
P=\sum_{j=0}^m M_{l+j}-(m+1)\big[E(p,A,B)+E(l,B,A)\big].
```

As a polynomial in $A,B,D$, it only contains $AB,AD,BD,D^2$. The four coefficients are polynomials of total degree at most five in $l,m,p,r-1$. Indeed the summand has degree at most four in $j,l,m,p,r-1$, and summing $j^e$ up to $m$ raises the degree by at most one. All four coefficients are nonnegative. Section 5 gives the exact finite check. This proves the claim.

### Crossing the boundary of the active set

Let $G(u,v)=H(x-ru,y+rv)$ on the unit square. Fix $u$ and consider the derivative in $u$ as $v$ increases. Between the finitely many changes of active set the claim makes this derivative nondecreasing. At a cutoff an active summand disappears. Its derivative in $u$ just before it disappears is nonpositive, since both margins decrease and

```math
w_a=b\big[n^2+(n-b)(n-2a)\big]\ge0
```

for $0\le a,b\le n$, and similarly for $w_b$. Thus the jumps are upwards or zero. A term identically on the boundary contributes zero. It follows that $G_u(u,1)\ge G_u(u,0)$ except possibly at the finitely many breakpoints of these two edge functions. Both edges are continuous and piecewise polynomial. Integration in $u$ gives (3).

## 4. A discrete estimate for the total weight

For integer $0\le t\le n$, define

```math
U(t)=(10n^2-5nt)(t^3-t)+t^5-t,\qquad
F(t)=5tU(t)-(n-t)(5n-2t)t^4.
```

Summing $a(t-a)$ and $a^2(t-a)^2$ gives $(t^3-t)/6$ and $(t^5-t)/30$. Consequently

```math
30\sum_{a=1}^{t-1}w(a,t-a)=U(t),\qquad
30T=U(n),\qquad 30W=\sum_{d\ge1}U((n-qd)_+).
```

With $z=(t-q)_+$ we have

```math
9q\big[U(t)+U(z)\big]\ge F(t)-F(z). \qquad (4)
```

For $t<q$ this follows from $U(t)\ge0$ and $F(t)\le5tU(t)$. For $t\ge q$ the inequality is strict. After substituting $`t=z+q,\ n=t+A,\ q=2+R`$, the difference is a polynomial of degree at most six in $A,z,R$ with nonnegative coefficients in the binomial basis and positive constant term. This is the last check below.

Sum (4) along $`n,(n-q)_+,(n-2q)_+,\ldots`$ down to zero. The first step is strict because $n\ge q$. The right side telescopes to $F(n)=5nU(n)$. Division by 30 proves (2).

## 5. Checking the algebra with integers

A polynomial $L$ in $s$ variables of total degree at most $e$ has the identity

```math
L(X)=\sum_{|\alpha|\le e} c_\alpha\prod_{i=1}^s\binom{X_i}{\alpha_i},\qquad
c_\alpha=\sum_{0\le\beta\le\alpha}(-1)^{|\alpha|-|\beta|}
\left(\prod_i\binom{\alpha_i}{\beta_i}\right)L(\beta).
```

This follows by applying the univariate forward-difference formula to each variable. The basis factors are nonnegative at all nonnegative integer arguments. Only the integer variables are expanded in this basis. The real margins and $D$ enter through the four ordinary monomials indicated in Section 3.

The [standalone checker](../pruebas/quartic.py) evaluates every coefficient in the two identities. It requires only Python 3.9 or later.

~~~sh
python3 pruebas/quartic.py
~~~

| Polynomial | Total coefficients | Positive | Zero |
|---|---:|---:|---:|
| $[AB]P$ | 126 | 19 | 107 |
| $[AD]P$ | 126 | 43 | 83 |
| $[BD]P$ | 126 | 43 | 83 |
| $[D^2]P$ | 126 | 99 | 27 |
| Gap in (4), $t\ge q$ | 84 | 46 | 38 |

The degree bounds make these finite checks valid for arbitrary $k$.

## 6. Formal proof

The [Lean statement for a finite string](../formal/Erdos176.lean) is named **threshold_two_quartic**. Its dependencies are propext, Classical.choice and Quot.sound. It is independent of the Python checker. The [more general formal statement](../formal/Erdos176/Quartic/Bound.lean) uses integer $b$.

The [algebraic proof](../formal/Erdos176/Quartic/Algebra.lean) evaluates the sum by removing its last slot. The [active interval lemma](../formal/Erdos176/Quartic/Active.lean) then accounts for both boundary terms. To prove (3) the [kernel proof](../formal/Erdos176/Quartic/Kernel.lean) splits at the rational cutoffs and uses an exact quadrature rule for cubics on each piece. Its nodes are at fractions $1/6,1/2,5/6$ of the piece, with weights $3/8,1/4,3/8$. Thus all nodes are strictly inside the piece. The [second moment](../formal/Erdos176/Quartic/Moment.lean) and [total weight](../formal/Erdos176/Quartic/Mass.lean) are then computed over the integers.

The constant in the theorem is $9/5$. [Goss's conjecture](goss.md) asks for $1$.
