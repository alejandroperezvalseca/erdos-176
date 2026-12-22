#set document(title: "The square bound for fixed-length progression discrepancy",
    author: "Alejandro Perez-Valseca", date: datetime(year: 2026, month: 12, day: 22))
#set page(paper: "a4", margin: (x: 72pt, top: 61pt, bottom: 62pt))
#let ink = rgb("#17262b")
#let accent = rgb("#145a60")
#let muted = rgb("#3c545a")
#set text(font: "Libertinus Serif", lang: "en", fill: ink, size: 12.3pt)
#set par(justify: true, leading: .73em, spacing: .98em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: 1.08em, below: 1.08em)
#show link: set text(fill: accent)
#show raw: set text(font: "DejaVu Sans Mono", size: .82em)
#show heading.where(level: 1): it => block(above: 0pt, below: 12pt)[
  #text(18pt, fill: accent, weight: 650)[#it.body]]
#let head(title) = block(above: 1.15em, below: .82em)[#text(14pt, weight: 650, fill: accent)[#title]]
#let label(s) = text(weight: 650, fill: accent)[#s]
#let note(body) = block(width: 100%, above: 10pt, below: 10pt, inset: (left: 11pt, y: 1pt),
    stroke: (left: 1.25pt + accent))[#body]
#let code = "https://github.com/alejandroperezvalseca/erdos-176"
#let tree = code + "/tree/c392adf0a5fd9b73457bb6b19280173718902420"
#let src(file, body) = link(code + "/blob/c392adf0a5fd9b73457bb6b19280173718902420/" + file,body)
#let formal-rev = "ababa5f317641f426a26fdd8c739980fda654bb6"
#let formal(file, body) = link(code + "/blob/" + formal-rev + "/" + file,body)
#let thpv = "https://github.com/thpvz1437/erdos-176-quadratic-discrepancy"
#let goss = "https://doi.org/10.5281/zenodo.21430486"
#let erdos = "https://www.erdosproblems.com/176"


#text(9pt, tracking: 1.15pt, fill: accent, weight: "bold")[DISCREPANCY THEORY  /  22 DECEMBER 2026  /  VERSION 3]
#v(13pt)
#block(width: 100%)[
  #set par(leading: 4.5pt, justify: false)
  #text(size: 26.4pt, weight: 650)[The square bound for fixed-length\ progression discrepancy]
]
#v(7pt)
#text(14pt, fill: muted)[Alejandro Perez-Valseca]
#v(9pt)
#line(length: 100%, stroke: .55pt + rgb("#90aaae"))
#v(4pt)
#label[Abstract.] For each integer $k>=2$ we prove that every sequence of $k^2$ signs contains an arithmetic progression of $k$ terms whose sum has absolute value at least two. This proves a conjecture of Matthew J. Goss, Jr. on the discrepancy-two part of Erdős problem 176. For odd $k$ we compare two estimates for a squared norm. One estimate uses cancellation between complementary steps. The other reads the same progressions in both directions and uses counts of opposite signs in columns. A finite part of the proof consists of reproducible integer calculations. A known construction gives equality whenever $k$ is one less than a power of two. We formalize the bound and the equality in Lean 4.

#v(13pt)
= 1. The result
For a sequence $f$ on the integers $0 <= x < n$ with values in $brace.l -1,1 brace.r$, write
$ S_f (a,d) = sum_(j=0)^(k-1) f(a+j d), quad d >= 1, quad 0 <= a <= a+(k-1)d < n. $
Let $N(k,2)$ be the least $n$ such that every such sequence has $abs(S_f (a,d)) >= 2$ for some admissible pair $(a,d)$. We call a sequence with all these sums of absolute value at most one an _avoiding sequence_.

#note[
  #label[Theorem 1.] For every integer $k >= 2$ we have $N(k,2) <= k^2$.

  #label[Corollary 2.] For every integer $m >= 2$,
  $ N(2^m-1,2) = (2^m-1)^2. $
]

*Proof of the corollary.* The #link(thpv + "/blob/v1.0.0/lean/Erdos176/Stripes.lean")[stripe construction] of [3] takes $p=2^m$, $k=p-1$, and repeats $p/2$ plus signs followed by $p/2$ minus signs. Within the first $k^2 - 1=(k-1)p$ positions, a progression of $k$ terms has step $d<p$. Append one term in the infinite repetition. Writing $d=2^s u$ with $u$ odd, partition the resulting $p$ terms into $2^s$ groups of $2^(m-s)$ consecutive terms. In each group the two halves cancel in pairs, since
$ 2^(m-s-1)d = (p/2)u equiv p/2 mod p. $
Deleting the appended term leaves a sign. Theorem 1 now proves equality. $square.stroked$

Sections 2–28 give the argument and its #link(tree)[integer calculations]. Section 29 describes the #formal("formal/Erdos176/Goss/Universal.lean")[formal proof], its computational assumptions and how to reproduce it.

#pagebreak()

= 2. Context and organization of the proof

#head[The discrepancy-two question]
Erdős and Graham asked for bounds on $N(k,ell)$ for several thresholds $ell$ [1]. Goss [2] conjectured the particular square bound of Theorem 1. For even lengths, the parity argument below already works on $k(k-1)+1$ sites. For odd lengths, the weighted second moment in [4] gives $N(k,2)<=2k^2+2k-4$. The authors of [3] proved $N(k,2)<=18k^2$ in Lean and obtained the lower examples used in Corollary 2. Other relevant formal results include the polynomial and cubic estimates in [5, 6].

A separate suggestion in the discussion of [1] was $N(p,2)=p(p-1)+2$ for every prime $p>=11$. The predicted value at 31 is 932, whereas Corollary 2 gives $N(31,2)=961$. A witness of length 960 consists of 30 copies of two opposite blocks of length 16.

The #src("formal/Erdos176/PrimeLower.lean")[lower bound] $p(p-1)+2<=N(p,2)$ holds for all odd primes. On $p(p-1)+1$ sites alternate signs in the long column modulo $p$ and assign equal numbers of constant columns of each sign to the rest. A step below $p$ visits every column, and step $p$ fits only in the long column. Hence $N(p,2)/p^2$ tends to one along the primes.

#head[Even lengths]
If $k$ is even, avoidance forces every sum to vanish. Subtracting unit-step windows at consecutive starts gives $f(x+k)=f(x)$ whenever both positions lie in the square. The progression starting at zero with step $k$ is monochromatic. Its sum has magnitude $k$, which proves the theorem in this case.

#head[Odd lengths]
In the rest of the proof $k$ is odd. Avoidance forces every $k$-term sum to be a sign. We use this in two ways. For short lengths we show that a sum of squares cannot have the value it would take on an avoiding sequence. For the other lengths we sum $k+1$ signs at a time and take out a smoothed periodic part. The residual must have small norm, yet its correlations with several individual slots force a large norm.

#align(center)[
  #set text(size: 10.75pt)
  #table(
    columns: (1.3fr, .5fr, 1.18fr),
    inset: (x: 6pt, y: 5.2pt),
    align: (left, right, left),
    stroke: none,
    table.hline(stroke: .6pt+accent),
    table.header([*Odd lengths*], [*Count*], [*Method*]),
    table.hline(stroke: .4pt+accent),
    [3 through 201, and 205], [101], [Integer matrices],
    [The eight in $cal(E)$], [8], [Column scores],
    [All other $k<1940$], [860], [Short comparison],
    [$k>=1940$], [Infinite], [Uniform inequalities],
    table.hline(stroke: .6pt+accent),
  )
]
$ cal(E) = brace.l 207,211,213,217,225,231,235,241 brace.r . $

The construction of the test vectors in Sections 12 to 22 is common to the last three rows. The eight exceptional lengths require keeping the minority count in each column until after the two orientations have been combined.

#pagebreak()

= 3. Integer matrices for short lengths

Suppose $k$ is one of the 101 lengths in the first row of the table. Write $n=k^2$ and $h=(k+1)/2$. For a real vector $x$ indexed from zero, put
$ A(x) = sum_(d=1)^k sum_(a=0)^(n-1-(k-1)d) S_x (a,d)^2, quad
  B(x) = S_x (0,k+1)^2 . $
There are $(k^3+k)/2$ progressions in $A$. Step $k+1$ fits just once, and no larger step fits. With parameters $b,c,e,w$ define
$ v_i = min(i+1+e,b,n-i+e) + c bold(1)_(h divides i), quad
  D(x) = sum_(i=0)^(n-1) v_i x_i^2 . $

#head[The excess of one]
For $11<= k <=183$ use $(b,c,e,w)=(k-1,k,0,k-3)$. For $185<=k<=201$ and for $205$ use
$ (b,c,e,w) = (k-2,(3k-1)/2,0,(3k-13)/2). $
The form to test is $Q(x)=2 A(x)+w B(x)-D(x)$. In both ranges
$ sum_i v_i = sum_(t=0)^(b-1) (k^2-2t) + c(2k-1) = k^3+k+w+1. $
Indeed $n-1=2h(k-1)$, and each summand of the first sum counts one level of the truncated distance from the ends. For an avoiding sequence $f$, every squared sum is one and $D(f)=sum_i v_i$. Thus $Q(f)=-1$.

#head[The four shortest odd lengths]
Use the following parameters in the same definitions.

#align(center)[
  #set text(size: 10.8pt)
  #table(
    columns: (54pt, 54pt, 54pt, 54pt, 54pt),
    align: center, stroke: none, inset: 3.4pt,
    table.hline(stroke: .55pt+accent),
    [$k$], [$b$], [$c$], [$e$], [$w$],
    table.hline(stroke: .4pt+accent),
    [3], [5], [3], [0], [2],
    [5], [10], [3], [0], [2],
    [7], [18], [13], [1], [4],
    [9], [10], [7], [1], [4],
    table.hline(stroke: .55pt+accent),
  )
]

Set $M=sum_i v_i$ and $P=k^3+k+w$. In these cases use the form
$ Q(x)=M(2A(x)+w B(x))-P D(x). $
It would vanish on every avoiding sequence. In all 101 cases it therefore suffices to prove that $Q$ is positive definite.

#pagebreak()

= 4. Exact positive definiteness checks

#head[Matrix entries and reflection]
Write $Q(x)=x^top G x$. For the matrix of $A$ the $(i,j)$ entry, $i<=j$, counts the progressions containing both sites. At step $d$, if $j-i=r d$ with $r$ a nonnegative integer, the allowed slots for $i$ are the integers between
$ max(0,k-1-floor((n-1-i)/d)) quad "and" quad min(k-1-r,floor(i/d)). $
Otherwise the contribution is zero. This also applies when $i=j$. The additional step and the diagonal form can now be inserted directly.

Put $z=(n-1)/2$. Reflection about $z$ preserves $Q$, so it has no cross term between its symmetric and antisymmetric subspaces. Divide each restriction by two. With the first $z$ coordinates free the two blocks have entries
$ G_(i j) plus.minus G_(i,n-1-j), quad 0 <= i,j < z. $
For the symmetric block allow the middle coordinate to be twice a final free variable. This appends a column with entries $2 G_(i z)$ and last diagonal entry $2 G_(z z)$. The antisymmetric block has zero middle coordinate.

#head[Integer elimination]
For each block of size $s$, let $L=2^62-1$ and multiply by the largest integer factor keeping all entries of magnitude at most $L$. Put $R=(s-1)2^30+1$. Process the rows in order. With current diagonal entry $a$, check $a>R$ and take $d=floor(sqrt(a-R))$. Form a vector which is zero in earlier coordinates, equals $d$ here and has each subsequent entry equal to the current off-diagonal entry divided by $d$ and rounded to the nearest integer, breaking ties towards zero. Subtract its outer product.

The processed diagonal is now at least $R$, and the processed off-diagonal entries have magnitude at most $d/2<=2^30$. No later update touches them. At completion the residual is strictly diagonally dominant with positive diagonal. By $2 abs(u v)<=u^2+v^2$ it is positive definite, and adding back the outer products preserves this property.

#head[Range of the calculation]
The #src("pruebas/goss.cpp")[portable checker] and the #src("pruebas/goss_avx.cpp")[tiled checker] test all pivots. They check that every entry of each subtracted vector has magnitude less than $2^31$ and that every running sum of squares in a coordinate is bounded by its original diagonal. By Cauchy-Schwarz, every partial sum of products then has magnitude at most $L$. Each updated entry fits in a signed 64-bit integer since $2L<2^63$. Both blocks pass for each of the 101 lengths. The #src("resultados/goss.txt")[table] records the smallest pivot of each block. Section 28 describes how to regenerate it.

#pagebreak()

= 5. Columns of the square

Suppose now that $k>=203$ is odd and $f$ is an avoiding sequence of length $n=k^2$. From here on put
$ p=k+1=2h, quad q=k-1, quad n=p q+1. $
All intervals of sites are integer intervals. Index $f$ from zero, arrange the first $p q$ signs in $q$ rows of length $p$, and keep the last sign separately. For $0<=j<=11$ remove $j$ rows at each end. Write
$ A_j = brace.l x : p j <= x < p(q-j) brace.r, quad s_j=q-2j, $
$ F_j (b) = sum_(x in A_j, x equiv b " mod " p) f(x), quad
W_j = sum_(b=0)^(p-1) (s_j^2-F_j (b)^2), quad W=W_0 . $

#head[Deleting rows]
In a column with $a$ signs of one kind and $b$ of the other we have $(a+b)^2-(a-b)^2=4a b$. Thus $W_j$ counts four times the number of unordered opposite pairs within columns. It decreases with $j$ and
$ W - 8p j s_j <= W_j <= W <= p q^2 . quad (1) $
Indeed, if the deleted signs in a column have minority count $r$, the number of lost pairs is at most $(2j-r)s_j+r(2j-r)<=2j s_j$, since $s_j>=2j$.

#head[Interlacing]
If $g$ is a proper positive divisor of $p$, put $r=p/g$. The $r$ full columns with a common residue modulo $g$ interlace to form $r q$ terms of step $g$. Divide them into $r$ consecutive blocks of $q$ terms. Each extends on at least one side to a $k$-term progression, so its sum has magnitude at most two. The total of the $r$ column sums is therefore bounded in magnitude by $2r$, or $2r(j+1)$ after deletion.

When $r$ is odd this gives
$ W_j >= p/r (s_j^2-4r^2 (j+1)^2) . quad (2) $
In fact, for $abs(y_i)<=s$ the expression
$ (sum_(i=1)^r y_i)^2 + sum_(i=1)^r (s^2-y_i^2) $
is affine in each variable and has a minimum at a vertex. There the first term is at least $s^2$, since $r$ is odd, and the second is zero. Apply this inequality to each group of columns. We will use (2) only for $r=3,5,7$.

#pagebreak()

= 6. Two diagonals and two cycles

#head[Opposite reference signs]
Fix $j$ and abbreviate $s=s_j$, $a=2j+2$. Pair columns $b$ and $b+h$. For each pair choose reference signs $w_b=-w_(b+h)$ minimizing the total number of disagreements in $A_j$. The choice may depend on $j$. If the two error counts are $m_1,m_2$, put $M_b=m_1+m_2$ and $d_b=abs(m_1-m_2)$. These quantities are indexed modulo $h$. Then
$ 0 <= M_b <= s, quad d_b <= min(M_b,a). $
The first upper bound follows by flipping the references. For the second, the pair of column sums adds to a number of magnitude $2d_b$. Apply interlacing with $r=2$.

Indeed if $w$ is the reference for the first column, the sums are $w(s-2m_1)$ and $-w(s-2m_2)$. The contribution of the pair to $W_j$ is
$ 2 M_b (2s-M_b)-2d_b^2 >= V(M_b), quad
V(m)=2m(2s-m)-2min(m,a)^2. quad (3) $

#head[The two special columns]
For $b=0,h$ consider $g_i^b=f(b+p i)$ with $0<=i<=L_b$, where $L_0=q$ and $L_h=q-1$. The first diagonal has $k$ terms, hence sum of magnitude one. Dropping its last sign gives $abs(F_0 (0))<=2$. Interlacing the diagonals also gives $abs(F_0 (h))<=4$ by dividing their $2q+1$ terms of step $h$ into two blocks of length $k$ sharing their middle sign. Thus
$ abs(F_j (0))<=a, quad abs(F_j (h))<=a+2, quad
W_j>=2s^2-a^2-(a+2)^2 . quad (4) $

Complete the two strings to cyclic words $G^0,G^h$ of length $p$. One extra sign makes the first sum zero, and two extra signs make the second sum have magnitude at most two. Let $Delta_g (d)$ count positions where a cyclic word $g$ disagrees with its shift by $d$. Set
$ Delta(d) = (Delta_(G^0) (d)+Delta_(G^h) (d))/2, quad
T=sum_(d " mod " p) Delta(d) >= p^2/2-1 . quad (5) $
This follows by counting ordered opposite pairs in each cycle. For shifts $x,y$, the three numbers $Delta(x),Delta(y),Delta(x+y)$ satisfy the triangle inequalities and sum to at most $2p$. Compare three binary signs at a time and average over the two cycles.

#pagebreak()

= 7. A grid forces disagreements

For each of the two diagonals form the square $H^b_(i v)=f(b+k i+v)$ with indices from zero to $L_b$. Its diagonal is $g^b$. Rows and columns have sums of magnitude at most one for $b=0$ and at most two for $b=h$. In the second grid a row extends by one sign on the right. A column extends forwards if $h+v<k$ and backwards otherwise.

#head[The second window]
For $i!=v$ write $d=i-v$ as a signed integer and put $z_l=f(b+p v+l d)$ at the indices where this is defined. Suppress the superscript $b$. We have
$ z_0=g_v, quad z_1=H_(v i), quad z_k=H_(i v), quad z_p=g_i. $
Let $S=sum_(l=1)^k z_l$. The second windows in the two directions have sums $S+g_i-H_(v i)$ and $S+g_v-H_(i v)$. Both are signs. For opposite diagonal entries they cannot differ by four. Thus
$ (g_i-g_v)(H_(v i)-H_(i v)) in brace.l 0,4 brace.r . $
For opposite entries, a zero product forces the two crossed signs to agree, so the first of these window sums equals $g_i$. A product of four makes both sums equal to $S$, so at most one of the two orders fails to have the prescribed sum.

Summing the product over the square gives twice the sum over $i$ of $g_i$ times column sum minus row sum. In the first grid the absolute row and column sums are bounded by one, and in the second by two. This gives upper bounds $4k$ and $8q$. Each unordered pair with product four contributes eight. So among ordered pairs with opposite diagonal signs, at most $k/2+q$ exceptions across the grids fail
$ sum_(l=2)^p z_l=g_i . quad (6) $

#head[Selecting the step residues]
From now on step sets are taken modulo $p$. Define
$ I=brace.l d:w_d !=w_(2d) brace.r, quad A=I^c, quad
J=brace.l d in A:2d in I brace.r, quad C=A without J. $
Exactly one of $d,d+h$ belongs to $I$, because doubling identifies them and their reference signs are opposite. For $d in I union J$ select ordered pairs in each completed cycle with $i-v equiv d$ modulo $p$, $G_i^b=w_(b+d)$ and $G_v^b=-w_(b+d)$. At each step residue there are $Delta(d)$ selected pairs across both cycles. Indeed the two directions of change occur equally often in each cycle.

#pagebreak()

= 8. Charging the selected pairs

Use $c=1$ for $I$ and $c=3$ for $J$. Retain the indices
$ j+c <= i <= L_b-j-c, quad j <= v <= L_b-j $
that satisfy (6). For a fixed step residue, any excluded cycle index outside $j,...,L_b-j$ loses at most one pair, since the two roles require opposite signs. The two grids together lose at most $4j+3$ pairs this way, then at most $4c$ more from restricting $i$. Each step set has size at most $h$. Including the exceptions in (6), the respective total allowances are
$ E_I=(2j+5)p, quad E_J=(2j+9)p. $
For even $h$ we may take $E_I=(2j+4)p$. In fact, $2I$ visits all even residues exactly once. Their reference signs are balanced because $h$ is even. Hence $w_d=-w_(2d)$ is balanced on $I$, and each of the four extra excluded indices for $i$ across both grids loses at most $h/2$ pairs, saving $p$.

#head[The sites of a disagreement]
The early sites $z_l$ for $1<=l<=c+1$ lie strictly between the two diagonal positions and belong to $A_j$. At $b=0$ the endpoint with $v=q-j$ may be just outside the strip, but these interior sites still fit. The late sites $z_(p+l)$ for $1<=l<=c$ also fit by the extra margin at $i$ and $abs(d)<p$.

Write $sigma=g_i=w_(b+d)$. If a window starting at $l$ has sum $sigma$ and $z_(k+l)=sigma$, shifting it forces $z_l=sigma$ and preserves the sum, since the next sum is $2sigma-z_l$. Start with (6).

#label[Steps in $I$.] At least one of $z_(p+1),z_2$ disagrees with its reference. Otherwise the shift forces $z_2=sigma$ while $w_(b+2d)=-sigma$.

#label[Steps in $J$.] If $z_(p+1),z_(p+2)$ agree with their references, they both equal $sigma$, so $z_2=z_3=sigma$. If $w_(b+3d)!=sigma$ this gives a disagreement at $z_3$. Otherwise a correct $z_(p+3)$ forces $z_4=sigma$, contradicting $w_(b+4d)=-sigma$ if $z_4$ is correct. Thus the four roles are $p+1,p+2,4$ and one of $3,p+3$, with that last choice determined by the step residue. All choices of roles are the same in both grids, since adding $h$ flips every reference sign.

#head[Multiplicity]
For fixed $b$, step residue and role, a site identifies the pair. If signed steps differ by $u p$, equality at an early site $l$ makes the two $i$ indices differ by $(p-l)u$, while at a late site $p+l$ it makes the two $v$ indices differ by $-(p+l)u$. The ranges above force $u=0$. The sites from the two grids lie in paired columns. Hence there are errors $epsilon_d>=0$ summing to at most $E_I$ such that
$ Delta(d)<= M_d+M_(2d)+epsilon_d quad (d in I). quad (7) $
For $J$ the corresponding bound uses $M_d+M_(2d)+M_(3d)+M_(4d)$ and errors summing to at most $E_J$. The two choices of the third role use the same pair of columns.

#pagebreak()

= 9. The count for even half-period

Suppose $h$ is even. Split the shifts into quartets separated by $p/4$. Since $I$ chooses one member of each opposite pair, its two selected members in a quartet are adjacent. Rotate so that the four changes are $a,b,c,e$ in order and $a,b$ are selected. Put $X=a+b$, $Y=c+e$ and $z=Delta(p/4)$. The triangle and perimeter bounds in Section 6 give
$ z<=X, quad Y<=X+2z, quad Y<=2p-z. $
Indeed $c<=b+z$ and $e<=a+z$. Thus $X+Y<=4X$. Adding the first bound on $Y$ to twice the second gives $3Y<=X+4p$. Together these imply
$ 3(X+Y)<=4X+4min(2X,p). quad (8) $

#head[Using the common double]
The selected shifts have the same double modulo $h$. If their two counts are $x,y$ and their common doubled count is $u$, then (7) bounds $X$ by $x+y+2u$ plus the two errors. The right side of (8) increases by at most twelve per unit of error. Also
$ min(2x+2y+4u,p)<=min(2x,p)+min(2y,p)+min(4u,p). $
Each column pair occurs once among $x,y$ over all quartets. A column pair occurs at most once as a common double, since the quartets are indexed by residues modulo $p/4$ and doubling sends these injectively into the residues modulo $h$.

#note[
  #label[Even half-period estimate.] Define
  $ P(m)=12m+4min(2m,p)+4min(4m,p), $
  $ B=3(p^2/2-1-4(2j+4)p). $
  Summing (8) over the quartets and using (5) gives
  $ sum_(b=0)^(h-1) P(M_b)>= B. quad (9) $
]

In (8) we apply one truncation to the sum of the two selected changes. The common double enters this truncation with multiplicity two, which gives the term involving $min(4m,p)$.

In the next two sections we establish an alternative to (9) when $h$ is odd. If $3 divides p$ and $h$ is odd, the interlacing estimate (2) alone suffices for our calculations.

#pagebreak()

= 10. The count for odd half-period

Suppose $h$ is odd and $3$ does not divide $p$. Let $E$ be the even step residues, $F=E inter A$ and $a=abs(F)$. For a set $S$ of shifts write $L(S)=sum_(d in S) Delta(d)$. Use
$ e=L(E), quad r=L(F), quad i_star=L(I), quad j_star=L(J), quad c_star=L(C), $
$ V_c=sum_(d in I) min(2 Delta(d),p). $
We claim that
$ V_c>=(2p^2)/9-2 quad "or" quad 2i_star+j_star>=p^2/2-2. quad (10) $

#head[Changes within each parity]
For one cycle $g$ put $u_g=sum g_i$ and $z_g=abs(sum (-1)^i g_i)/p$. Let $z$ denote the mean of the two values $z_g$. Counting changes separately among the even and the odd positions gives
$ e_g=sum_(d in E) Delta_g (d) = (p^2 (1-z_g^2)-u_g^2)/4 . $
The cycle differs from the nearer alternating sequence at $(1-z_g)p/2$ positions. At any even shift it therefore changes in at most $(1-z_g)p$ positions and at an odd shift in at least $z_g p$. The bounds with $z$ apply to the mean $Delta$.

Doubling maps $I$ bijectively to $E$. Hence $e<=V_c$ since $Delta(2d)<=min(2 Delta(d),p)$. Also $I=(E without F) union (F+h)$, disjointly, and $r<=(1-z)p a$.

#head[Truncation]
If $z<=1/2$, an even shift contributes at least $Delta/(1-z)$ after truncation and an odd shift at least $2z p$. It follows that
$ V_c >= (e-r)/(1-z)+2z p a >= (2z)/(1-z)e. quad (11) $
The second inequality uses $r<=(1-z)p a$ and $2z<=1$.

If $z>=1/2$, every even shift contributes twice its change count and every odd shift contributes $p$. Thus
$ V_c=2(e-r)+p a>=2e+(2z-1)p a. quad (12) $
All these statements also apply to either cycle individually. The map $x |-> min(2x,p)$ is concave, so $V_c$ is at least the mean of the corresponding individual truncated sums.

#pagebreak()

= 11. The parity alternative

#label[Case 1.] Suppose $z<=39/100$. If both $z_g<=1/2$, use $e_g$ for $z_g<=1/3$ and $(2z_g)/(1-z_g)e_g$ otherwise. Both are at least $(2p^2)/9-2$ in their respective ranges. For the second bound the leading coefficient is $frac(z_g (1+z_g),2)$, and the error is at most two since $abs(u_g)<=2$.

If one value $z_1$ exceeds $1/2$, use $2e_1$ by (12) and $e_2$ for the other. Since $2z_1^2+z_2^2<=8z^2$, averaging yields
$ V_c >= (3-8z^2)/8 p^2-2 >= (2p^2)/9-2. $

#label[Case 2.] For $39/100<=z<=1/2$, the individual formulas give $e>=(1-2z^2)p^2/4-1/2$. Apply (11) and use
$ (z(1-2z^2))/(2(1-z)) >= 2/9. $
The left side exceeds $2/9$ at $39/100$ and is increasing on this interval because $1-6z^2+4z^3>=0$.

#label[Case 3.] For $z>=1/2$, the sum of the two squared imbalances is at most $1+(2z-1)^2$, so $e>=z(1-z)p^2/2-1/2$. If $a>=z p/3$, (12) gives
$ V_c>=z(2-z)p^2/3-1>=p^2/4-1. $
Otherwise $i_star>=e-r+z p a$. Doubling maps $C$ bijectively to $F$, since $A$ chooses one representative of each pair and $C$ consists exactly of those whose doubles lie in $A$. Summing $2 Delta(d)+Delta(2d)<=2p$ gives $2c_star+r<=2p a$. Thus
$ c_star-i_star<=(1-z)p a+r/2-e<=3/2 (1-z)p a-e<=1/2. $
Now $2i_star+j_star=T+i_star-c_star>=p^2/2-3/2$. This proves (10).

#head[The resulting prices]
Modulo $h$, multiplication by $1,2,3,4$ is invertible. Each of $I,J$ projects injectively. With $U=sum_b min(2M_b,p)$ and $D=sum_b M_b$, (7) and the analogous count for $J$ give
$ V_c<=2U+2E_I, quad 2i_star+j_star<=8D+2E_I+E_J . $
Hence $sum_b P(M_b)>=B$ for at least one of the following two rows.
$ mat(delim: #none,
 P(m), B;
 min(2m,p), ceil(p^2/9-1-(2j+5)p);
 m, ceil((p^2-4-2(6j+19)p)/16)) quad (13) $

#pagebreak()

= 12. The periodic part of a window

We now turn from lower bounds on the column variance to progressions with $p=k+1$ terms. Use all pairs $(a,d)$ with $d!=0$ and $0<=a,a+k d<n$, counting both orientations. Denote this set by $Omega$ and take all vector inner products over $Omega$ unless explicitly stated otherwise. Define
$ X_i (a,d)=f(a+i d), quad Z=sum_(i=0)^k X_i . $
Each window of $k$ terms sums to a sign. Deleting either endpoint gives
$ Z in brace.l 0,2,-2 brace.r, quad Z X_0=Z X_k=Z^2/2 . quad (14) $

#head[The column means]
Put $v_b=frac(F_0 (b),q)$ and extend $v$ periodically with period $p$. Set $v_star=sum_(b=0)^(p-1)v_b^2$ and $e_x=f(x)-v_x$ in the square, $e_x=0$ outside. Then
$ W=q^2 (p-v_star), quad sum_x e_x^2<=W/q+4, quad sum_x abs(e_x)<=W/q+2. quad (15) $
Both sums equal $W/q$ on the first $p q$ sites, by expanding the squares and using $abs(e_x)=1-f(x)v_x$. The only extra site is $p q$. On the rectangle, $e$ sums to zero within each column.

For any proper positive divisor $g$ of $p$ the mean of $v$ in each residue class modulo $g$ has magnitude at most $2/q$, by interlacing in Section 5. We will also use $abs(sum_(b=0)^(p-1)v_b)<=p/q$. Indeed the entire square decomposes into $k$ unit-step progressions of length $k$, and the means omit only its last sign.

#head[An operator on the circle]
Let $D_d u(x)=u(x)-u(x-d)$ on residues modulo $p$. Its adjoint is $D_(-d)$. Fix an integer $2<=m<=p/16$, put $rho=1-1/m$, $tau=m(m-1)$ and define
$ Y_d (x)=(v_x+v_(x-d))/2, quad
K_d (x)=sum_(l in ZZ) frac(rho^(abs(l)),2m-1) Y_d (x-l d). $
The weights sum to one, so $abs(K_d)<=1$. Substitution gives
$ K_d+tau D_d D_(-d) K_d=Y_d. $
Write $G_d=tau D_(-d)K_d$ and $P_d=Y_d-K_d=D_d G_d$. These symbols are local to the smoothing argument. In particular $G_d$ is a real vector, distinct from the binary cycles in Sections 6 to 11.

#pagebreak()

= 13. A bound for the smoothing operator

The definitions immediately give
$ K_(-d) (x)=K_d (x+d), quad G_(-d)=-G_d, quad sum_(x " mod " p) v_x G_d (x)=0. quad (16) $
For the last equality, set $T_d u(x)=u(x-d)$. The map $v |-> G_d$ is the product of the symmetric smoothing operator and $tau(T_d-T_(-d))/2$. They commute and the second factor is skew-symmetric.

Write $cal(K)=sum_(d=1)^(p-1) sum_(x " mod " p) K_d (x)^2$ and define $cal(G)$ similarly. We claim
$ cal(K)+cal(G)/tau <= (p/(2m)-7/8)v_star + (4 p^2)/q^2. quad (17) $
For fixed $d$ the left side contributes $sum_x K_d (x)Y_d (x)$ by the adjoint identity. Expand this as a weighted sum of $sum_x v_x v_(x-l d)$. The weights are
$ b_0=1/(2m), quad b_l=(2m-1)/(4m^2)rho^(abs(l)-1) quad (l!=0). $
They are obtained by averaging the smoothing coefficients at $l-1,l,l+1$ with weights $1/4,1/2,1/4$.

Sum over all $d$ modulo $p$, temporarily including zero. If $p$ divides $l$, the sum of those inner products is $p v_star$. Otherwise, with $g=gcd(l,p)$, for each $x$ the points $x-l d$ run equally often through the class of $x$ modulo $g$. Thus the total is $p$ times the squared norm of the vector of class means, repeated at their respective positions. By Section 12 this is at most $(4p^2)/q^2$.

#head[The multiples of the period]
The total extra weight at nonzero multiples of $p$ is
$ sum_(a in ZZ, a!=0)b_(a p)
= (2m-1)/(2m) rho^(p-1)/(sum_(r=0)^(p-1) rho^r)
<=1/(8p). $
Indeed the denominator after division by $rho^(p-1)$ is $sum_(r=0)^(p-1) rho^(-r)$, which is at least $p(1+(p-1)/(2(m-1)))>=8p$ by Bernoulli's inequality. Subtract the contribution $v_star$ from $d=0$ to obtain (17).

On directed progressions write $K(a,d)=K_d (a)$, and likewise $Y,P$. As $k equiv -1$ modulo $p$, each of these vectors is invariant under reversal $(a,d) |-> (a+k d,-d)$.

#pagebreak()

= 14. Cancellation at complementary steps

First, $norm(K)^2<=k cal(K)$. To see this, the number of valid starts at positive step $d$, for $1<=d<=k$, is $M_d=n-k d$, with $M_k=0$. Combine the lists for $d$ and $p-d$. In terms of the squared vector $K_d$, one begins at zero and the other at $d$ modulo $p$ by (16). Since $M_d equiv d+1$ modulo $p$ and $M_d+M_(p-d)=(p-3)p+2$, the lists cover $p-3$ full cycles plus residues $0,d$. Indeed, for $2<=d<=p-2$ the two partial cycles run from $0$ to $d$ and from $d$ through $p-1$ to $0$, both inclusive. At the two extreme steps one list is empty and the other has two extra residues. Thus the two lists together have sum bounded by $k sum_x K_d (x)^2$. Summing this bound over $d$ counts both orientations.

#head[The boundary identity]
Let $f^star (x)=f(n-1-x)$. For $d>0$ the two boundary sums $S_f (r,d)$ and $S_(f^star) (r,d)$ have length $k$, as in Section 1. We claim
$ 1/2 ⟨Z,P⟩
  &= sum_(x=0)^(n-1) f(x) G_(floor(x/k)+1)(x) \
  &quad + sum_(d=1)^q sum_(r=0)^(d-1)
   (S_(f^star) (r,d) G_d (d-r)-S_f (r,d) G_d (r-d)). quad (18) $

For fixed $d>0$ and $x$, sum $P_d (x-i d)$ over the slots $i$ where $x$ occurs in a valid progression. The complete sum for $0<=i<=k$ telescopes to zero. If $x<k d$, the cut at the left replaces that zero by $G_d (x)-G_d (r-d)$ with $r=x " mod " d$. If $n-1-x<k d$, the right cut adds $G_d (d-r')-G_d (x)$ with $r'=(n-1-x) " mod " d$. The contributions add even when both cuts occur. The removed slots would put the start below zero or the last site above $n-1$. These conditions are disjoint since $k d<n$.

Write $c=floor(x/k)$. The terms evaluated at $x$ have total coefficient
$ sum_(d=c+1)^q G_d (x) - sum_(d=q-c+1)^q G_d (x) = G_(c+1) (x). $
In fact, replacing $d$ by $p-d$ in the second sum and using (16) gives the identity, with $sum_(d=1)^q G_d=G_1$. The other two terms group by $r,r'$ into boundary progressions, giving (18).

This pairing is the reason for using the period $p=k+1$. The main contribution from the interior of every progression cancels before any absolute values are taken.

#pagebreak()

= 15. Estimating the boundary terms

Assume $ell<=W<=u$. Set
$ v=ceil(p-ell/q^2), quad V=ceil(u/q)+4, quad L=ceil(u/q)+2, quad t_0=k q. $
Here the scalar $v$ bounds $v_star$. Subscripts on $v$ will still denote column means.

#head[The first sum of (18)]
Write $f(x)=v_x+e_x$. In row $c$ with $c k<=x<(c+1)k$ there are $k$ distinct residues, missing only $-c-1$ modulo $p$. By (16) the periodic terms in that row sum to the negative of the term at the missing residue. The coefficients $e_x$ at occupied residues and the negative column means at missing residues occupy disjoint coordinates of the array $(G_d (y))_(d,y)$. As the missing residues are distinct over the rows, Cauchy-Schwarz bounds the first sum of (18) by $sqrt(V+v)sqrt(cal(G))$.

#head[The second sum of (18)]
In the reflected term with $r=0$ replace $G_d (d)$ by $G_d (0)$. This costs at most two at each of the $q$ steps since $G_d (d)-G_d (0)=P_d (d)$, $abs(P_d)<=2$ and the multiplier is a sign.

For each $d$, the reflected term now uses indices $0,...,d-1$, each exactly once. The original sequence at the complementary step $p-d$ uses $d,...,p-1$ after applying (16). For this count we may insert the missing boundary terms for step $k$ with coefficient zero. Each coordinate of the array of $G$ is now used at most once. There are $2sum_(d=1)^q d=t_0$ nonzero coefficients, all signs. Hence
$ ⟨Z,P⟩<=2c sqrt(cal(G))+4q, quad
  c=ceil(sqrt(t_0))+ceil(sqrt(V+v)). quad (19) $

#head[Combining the estimates]
Apply $4c sqrt(cal(G))<=k cal(G)/tau+4tau c^2/k$ and use (17) and $norm(K)^2<=k cal(K)$. We obtain
$ norm(K)^2+2⟨Z,P⟩<=k(p/(2m)-7/8)v+(4 k p^2)/q^2
  +(4m(m-1)c^2)/k+8q. quad (20) $
The use of two complementary steps ensures that the constant in front of $cal(G)$ matches the one needed in (17).

#pagebreak()

= 16. Four slots of a progression

Define $E_i (a,d)=e_(a+i d)$, with the zero extension in Section 12. Set
$ A=E_0+E_k, quad A'=E_(-1)+E_p, quad
H=Z-2/3 A+1/6 A'-K. $
This is the residual whose norm we will estimate in two ways. It is invariant under reversal.

#head[Where the variance enters]
We have
$ ⟨Z,E_0-E_(-1)⟩>=W. quad (21) $
Collect the terms multiplying $e_x$. At each step with $y=x+p d$ in the square, subtracting two consecutive windows leaves $f(x)-f(y)$. If $x+k d$ fits but $y$ does not, the remaining term $e_x Z(x,d)$ is nonnegative by (14). The reverse situation is impossible, since $x+k d$ lies between $x$ and $y$. Ordered pairs in a full column of the rectangle give
$ sum_(x,y) e_x (f(x)-f(y))=q^2-F_0 (b)^2 $
because the column sum of $e_x$ vanishes. Pairs involving the last sign also contribute nonnegatively, since $e_x$ is zero or has the sign of $f(x)$. This proves (21).

Reversal and (14) give $⟨Z,A⟩=norm(Z)^2-2⟨Z,Y⟩$, since $v_(a+k d)=v_(a-d)$. Also $⟨Z,A-A'⟩>=2 W$. Consequently the terms containing $Z$ in the expansion of $norm(H)^2$ have total at most $2⟨Z,P⟩-2W/3$.

#head[The inner slots]
For a site $x=c k+u$, $0<=u<k$, put
$ D_x=brace.l -c,...,q-c brace.r, quad D_x^star=D_x without brace.l 0 brace.r . $
These are exactly the steps with $0<=x+k d<n$, including or excluding zero respectively. Each inner endpoint uses each site $q$ times. Together the endpoints run through all ordered distinct pairs in one column modulo $k$.

Each such column has $f$-sum of magnitude one and visits all but one residue modulo $p$. Its $e$-sum thus has magnitude at most $2+p/q$, with square at most ten for the lengths considered. Expanding the norm and using (15) gives
$ norm(A)^2<=2(q-1)V+20k. quad (22) $

#pagebreak()

= 17. The exterior slots

When both exterior sites are present they run through all ordered distinct pairs from the same column modulo $k+2$. Each exterior slot separately uses each site at most $q$ times. For example, with $x=a-d$ present, $x+p d$ must fit in the square, so $d in D_x^star$. Conversely, if two exterior sites $x$ and $x+(k+2)d$ are given, both ends of the window between them fit. Each column modulo $k+2$ has length $q-1$ or $q$, since $n=(k+2)(k-2)+4$, and visits distinct residues modulo $p$.

In such a column put $D=sum abs(e_x)$ and $U=sum e_x$. Define
$ a_0=max(0,floor((ell/q^2-3)/2)), quad b_0=q+5. $
Then $a_0<=D$ because $abs(e_x)>= (1-v_x^2)/2$ and at most three residues are missed. Also $abs(U)<=min(D,b_0)$ since the $f$-sum has magnitude at most $q$ and the $v$-sum at most $3+p/q$ by Section 12. Thus $U^2<=(a_0+b_0)D-a_0 b_0$, by factoring $(D-a_0)(D-b_0)$ for $D<=b_0$ and by monotonicity above $b_0$. Expanding over column pairs gives
$ 1/2 norm(A')^2 <= (q-1)V+(a_0+b_0)L-a_0 b_0 (k+2)=:X. quad (23) $

#head[Cross terms]
For fixed $x$, the steps with $x+p d$ in the square form an interval of size $q$ or $k$ inside $D_x$, including zero. The sum of $f(x+d)$ over that interval has magnitude at most two by completing to $D_x$. The sum of $v_(x+d)$ has magnitude at most $2+p/q$ by completing the period. Thus the sum of $e_(x+d)$ has magnitude at most six. Removing zero gives $⟨E_(-1),E_0⟩>=-6L-V$.

The product of $E_(-1)$ and $E_k$ sums over ordered distinct pairs modulo $p$, and hence is at least $-V$ by summing the squares of the column totals. Reversal gives
$ ⟨A,A'⟩>=-2(6L+2V). quad (24) $

To estimate $⟨E_0,K⟩$, complete the steps at a fixed site to the nonzero residues modulo $p$. The completed sum depends only on the site modulo $p$ and therefore cancels against the centered values $e_x$ except at the last site, which costs at most $2k$. Removing the extra step costs at most $L$. For $E_(-1)$ use $K_d (x+d)$ and remove at most two steps. Reversal gives
$ abs(⟨A,K⟩)<=2(2k+L), quad abs(⟨A',K⟩)<=2(2k+2L). quad (25) $

#pagebreak()

= 18. The common norm and the centered tests

#head[The upper estimate]
Combining (20) to (25) yields our upper bound for $norm(H)^2$. More precisely,
$ norm(H)^2 <= U_k (ell,u;m) := J/18 + k(p/(2m)-7/8)v
 + (4 k p^2)/q^2 + (4m(m-1)c^2)/k+8q, quad (26) $
where
$ J &= -12ell+8(2(q-1)V+20k)+X \
    &quad +8(6L+2V)+48(2k+L)+12(2k+2L). $
The input scalars $v,V,L,c$ are given in Section 15 and $X$ in Section 17. In the finite comparisons we round $J/18$ and each of the other terms separately upwards to integers. We then take the smallest result for the allowed integers $m$. Our lower estimates hold for each such $m$, so the choice can be made separately on every interval $ell<=W<=u$.

#head[Reading a window from an interior slot]
Fix $1<=j<=11$. Write $s=s_j$. For $x in A_j$, with $b=x " mod " p$, put
$ Phi_j (x)=s f(x)-F_j (b), quad omega_j (x)=abs(Phi_j (x))=s-f(x)F_j (b). $
These centered values have $Phi_j (x)=f(x)omega_j (x)$. In each column the $Phi_j (x)$ sum to zero. Over the strip the $omega_j (x)$ sum to $W_j$ and the $Phi_j (x)^2$ to $s W_j$.

For a progression $(a,d) in Omega$, set $x=a+j d$. Define $U_j (a,d)=Phi_j (x)$ if $x in A_j$ and $d in D_x^star$, and zero otherwise. To see the geometry of this definition, start instead with $x in A_j$ and $d in D_x^star$. Then for $0<=i<=j$,
$ y=x-(j-i)d in A_i, quad d in D_y^star. quad (27) $
Indeed $abs(d)<k<p$, and $y+k d$ lies between $x$ and $x+k d$. Taking $i=0$ shows that the original progression fits. The map $(x,d) |-> (x-j d,d)$ is bijective onto the set on which we use the test. In particular
$ norm(U_j)^2=q s_j W_j. quad (28) $

#pagebreak()

= 19. Correlation with the full window

For $x in A_j$ put $R_i (x)=sum_(d in D_x^star) Z(x-i d,d)$ for $0<=i<=j$. For any nonzero integer $l$ with $-j<=l<=k$ the sites $x+l d$, $d in D_x$, form a valid progression of length $k$, by (27). Subtracting $R_(i+1)$ from $R_i$ and restoring the cancelling zero terms gives the difference of two signs. Therefore
$ abs(R_j (x)-R_0 (x))<=2j. quad (29) $

#head[Three estimates in a full column]
Set $T_x=f(x)R_0 (x)$. For $d in D_x^star$ put $T(x,d)=f(x)Z(x,d)$, and set $T(x,0)=0$. Each $T(x,d)$ is zero or two by (14). The slot zero in $T_x$ contributes $q$, and each other slot contributes zero or $-2$ by including the zero step and using the progression in $d$. Hence $0<=T_x<=q$. These definitions apply throughout the full rectangle, since the argument for $R_0$ uses only nonnegative slots.

If $y=x+p d$ is in the same full column, the two windows starting at $x,y$ with steps $d,-d$ have the same interior sites. Thus
$ T(x,d)+T(y,-d)>=1-f(x)f(y), $
with equality for opposite signs. Summing over ordered pairs gives
$ sum_(x " in column " b) T_x >= (q^2-F_0 (b)^2)/2. quad (30) $

We also need a lower bound at a single site. For steps to the $q$ sites $y=x+p d$ of that full column,
$ T(x,d)>=f(x)f(x+d)-f(x)f(y). $
For a nonzero step, subtract the first two entries from $Z$, add the entry at $y$, and use the lower bound $-1$ on the resulting $k$-term sum multiplied by $f(x)$. For zero both sides vanish. For the other $k-q$ steps use $T(x,d)>=f(x)f(x+d)-1$. Summing, and using the unit-step sum over $D_x$, yields
$ T_x>=q-p-f(x)F_0 (b). quad (31) $

These three estimates will be used together. The column total controls the part common to all weights $omega_j (x)$, while (31) controls the extra weight placed on minority signs.

#pagebreak()

= 20. Restoring the deleted rows

Let $s=s_j$, fix one strip column $b$, and put $t=abs(F_j (b))$. Choose a sign $sigma$ with $sigma F_j (b)=t$ and put $v=sigma F_0 (b)$, so $abs(t-v)<=2j$. Here $v$ is a signed sum of the full column.

By (30) and $T_x<=q$ the remaining sites have total $T_x$ at least $(q^2-v^2)/2-2j q$. For each of the $(s-t)/2$ sites with sign $-sigma$, (31) gives $T_x>=q-p+v$. Write $omega_j (x)=(s-t)+(t-f(x)F_j (b))$. The second term is zero or $2t$, so
$ sum_(x " in strip column " b) omega_j (x)T_x
 &>= (s-t)((q^2-v^2)/2-2j q+t(q-p+v)) \
 &>= (s-t)((s+t)^2/2-(p-2j)t-4j^2). quad (32) $
The minority term has coefficient $2t dot (s-t)/2=t(s-t)$. The difference between the two parentheses is $2j^2-(t-v)^2/2>=0$.

#head[The cost of replacing $Z$ by $H$]
For endpoint slots $i=0,k$, $⟨U_j,E_i⟩<=W_j$. In fact, the site is $x+(i-j)d$. At a fixed $x$, summing the $f$ part over $D_x^star$ gives a sign minus $f(x)$. Its product with $Phi_j (x)$ is nonpositive.

For the periodic part, $D_x^star$ is a full period of steps with two residues missing, namely zero and $k-floor(x/k)$. Complete the period. Its sum depends only on $x$ modulo $p$ and so disappears against $Phi_j$. The zero term disappears in the same way. Removing the one other residue costs at most $omega_j (x)$ per site. This proof also gives $abs(⟨U_j,K⟩)<=W_j$, since $K_d (x-j d)$ is periodic in both variables and has magnitude at most one.

At the exterior slot $p$ the index $x+(p-j)d$ is valid and runs over a $k$-term progression when zero is restored. The $f$ part thus costs at most two and the periodic part at most one per unit of mass. Hence
$ ⟨U_j,E_p⟩>=-3 W_j. $
At slot $-1$ some indices can be missing. We count those explicitly next.

#pagebreak()

= 21. The remaining correlation

Let $N_j$ count pairs $x in A_j$, $d in D_x^star$ with $x-(j+1)d$ outside the square. If $b$ steps are missing at $x$, the valid consecutive segment including zero extends to a $k$-term progression of step $j+1$ in the square, since each residue class has at least $k$ sites. The $f$ part loses at most $b$ more per unit of mass and the periodic part at most another $b$. Since $omega_j (x)<=2s_j$,
$ ⟨U_j,E_(-1)⟩>=-3 W_j-4s_j N_j. $

Only the first and last rows of the strip can lose steps. At $x=p j+b$ in the first row the count is
$ max(0,q-floor(x/k)-floor(x/(j+1)))
= max(0,ceil((u_j-b)/(j+1))), quad u_j=max(0,q-j^2-3j). $
When the second expression is positive $floor(x/k)=j$, and otherwise the first is zero. Reflecting the last row gives $b=1,...,p$ in place of $b=0,...,p-1$. Consequently
$ N_j=2 sum_(a=1)^(u_j) ceil(a/(j+1))-ceil(u_j/(j+1)). quad (33) $

#head[Two forms of the estimate]
Combine (29), (32) and the four slot bounds. Write $V_s (t)=s^2-t^2$ and
$ B_j (t)=(s-t)((s+t)^2/2-(p-2j)t-4j^2)-(2j+10/3)V_s (t). $
The constant $10/3$ is $2(2/3)+6(1/6)+1$. Thus
$ ⟨H,U_j⟩>=sum_(b=0)^(p-1) B_j (abs(F_j (b)))-2/3 s_j N_j . quad (34) $
For a shorter bound, divide by $V_s (t)$ when $t<s$. Use
$ (s+t)/2 + ((p-2j)s-4j^2)/(s+t) >= sqrt(2p q-4j(p+q)). $
When $t=s$ the column contributes zero. In either case
$ ⟨H,U_j⟩ >= (sqrt(2p q-4j(p+q))-p-10/3)W_j-2/3 s_j N_j. quad (35) $
The full comparison keeps $B_j (t)$, whereas the short one uses (35).

#pagebreak()

= 22. Pairing the two orientations

Let $R$ be reversal, $(R U)(a,d)=U(a+k d,-d)$. It is a self-adjoint isometry and $R H=H$. For nonnegative weights $c_j$ let $U'=sum_j c_j U_j$. Expanding $norm(H-U'-R U')^2>=0$ gives
$ norm(H)^2 >= 4⟨H,U'⟩-2 norm(U')^2-2⟨U',R U'⟩ . quad (36) $

#head[Within one orientation]
Let $1<=i<j<=11$. In the support of $U_j$ put $x=a+j d$. By (27) the test $U_i$ takes its centered value at $x-(j-i)d$. At fixed $x$, summing the $f$ part over $D_x^star$ again gives a sign minus $f(x)$. The periodic part is bounded by completing $D_x^star$ as in Section 20. The missing residue now costs at most $s_i$ per unit of mass. Hence
$ ⟨U_j,U_i⟩<= s_i W_j quad (i<j). quad (37) $

#head[Between orientations]
Let $1<=i<=j<=11$. Write $b=i+j$ and $y=x+(k-b)d$. Initially assign the reverse test the value $s_i f(y)-F_i (y " mod " p)$ at every pair from the support of $U_j$. The site $y$ lies between $x$ and $x+k d$. As $0<k-b<=k$, the same argument gives at most $s_i W_j$ for this temporary inner product.

Two restrictions can remove this value. Count pairs $(x,d)$ with $x in A_j$, $d in D_x^star$ according to the following rules.

- Let $A_(i j) (x)$ count the steps for which $y$ is outside $A_i$.
- Let $D_(i j) (y)$ count pairs giving the indicated $y in A_i$ with $y-k d$ outside the square.

The first type costs at most $2s_i omega_j (x)$ per omission. For the second, $y$ is in its strip and the loss is at most $2s_j omega_i (y)$. Consequently
$ ⟨U_j,R U_i⟩ <= s_i W_j
  +2s_i sum_(x in A_j) A_(i j) (x) omega_j (x)
  +2s_j sum_(y in A_i) D_(i j) (y) omega_i (y). quad (38) $
This bound also holds when $i=j$. In Section 26 we use the counts themselves, retaining the positions of all omissions.

#pagebreak()

= 23. Bounding the omissions

#head[Counting from $x$]
Write $x=c k+u$ with $0<=u<k$ and $b=i+j$. As $d$ increases through $D_x$, the values of $y$ start at $c b+u$ and increase by $k-b$. Since $x>=j p$, we have $c b+u>=j b+j$. Indeed if $c=j$ then $u>=j$, and if $c>j$ then $b>=j$. After $i$ increments we reach at least $i p$, since
$ j b+j+i(k-b)-i p=(j-i)(b+1)>=0. $
The other end is the same after replacing $x$ by $n-1-x$, which is at least $j p+1$. The first reflected value is at least $j b+j+1$ since $b>=j+1$, giving the extra unit needed at the upper boundary.

Thus each end can lose at most $i$ steps. They cannot both lose steps, since this would give $q(k-b)>=n-2i p$ and hence
$ k<=2i p-b q<=4i, $
contrary to $k>=203$. We have shown $A_(i j) (x)<=i$.

#head[Counting from $y$]
The conditions before testing $y-k d$ imply that both $y$ and $y-(k-i)d$ are in the square. In fact $y-(k-i)d=a$. For fixed $y$ the interval of signed steps satisfying this weaker condition, including zero, has at most $ceil(k^2/(k-i))$ members and contains all $k$ steps with $y-k d$ in the square. Each extra step determines a unique $x$, so
$ D_(i j) (y)<=ceil(k^2/(k-i))-k=ceil((i k)/(k-i)). $

#head[The short reversal estimate]
Use these two bounds in (38) and sum the centered weights. This gives
$ ⟨U_j,R U_i⟩ <= (1+2i)s_i W_j+2ceil((i k)/(k-i))s_j W_i . quad (39) $
The estimates do not require any divisibility relation between the two slot indices. Only the nesting in (27) and completion of the steps modulo $p$ were used.

#pagebreak()

= 24. The infinite range

We first finish the proof for every odd $k>=1940$, without numerical iteration over $k$.

#head[A minimum variance]
At $j=0$ we have $V(m)>= (2q-4)m$ in (3). We claim $W>=k^3/14$. If $3 divides p$ use (2). For even $h$ the price in (9) is at most $36m$ and the target is at least $(7k^2)/5$. For odd $h$ with $3$ not dividing $p$, the first price in (13) is at most $2m$ and its target is at least $k^2/10$. The other price is $m$ and its target is at least $k^2/20$. Thus in the last three alternatives $sum_b M_b$ is at least $(7k^2)/180$, $k^2/20$ and $k^2/20$, respectively. Multiplication by $2q-4$ suffices in all three.

#head[The upper estimate]
In (26) take $m=16$ and $ell=u=W$. We may replace $X$ by the simpler bound $2q V$ on half the squared norm of $A'$, since each slot uses each site at most $q$ times. We have
$ V<=W/q+5<=(2W)/k, quad L<=V, quad v<=p, quad c<=3k, $
the last inequality following from $W<=p q^2$. Substitution gives
$ norm(H)^2 <= W/3+8V+9000k+(k p^2)/32 < W. $
Indeed $J/18<=W/3+8V+30k$, and the terms of (26) involving $c^2$ cost at most $8640k$. After division by $W$ the displayed bound is at most
$ 1/3+16/k+126000/k^2+14/32 (1+1/k)^2, $
which decreases and is below one at $k=1940$.

#head[The lower estimate]
In (36) take just $1<=j<=8$ with $c_j=1/(4k)$. The square root in (35) is at least $1.4k$, so its coefficient of $W_j$ is at least $0.39k$. By (33), $N_j<=k^2$, and (1) gives $sum_(j=1)^8 W_j>=8W-288k^2$. The eight diagonal terms of the first norm cost at most $W$ after scaling. Each off-diagonal term costs at most $k W$ before scaling, and each reversed term costs at most $35 k W$ by (39). Thus
$ norm(H)^2>=39/100 (8W-288k^2)-16/3 k^2-W-288/k W > W. $
For the last inequality use $k^2<=(14W)/k$. In units of $W$ the lower bound is at least
$ 2.12 - frac(14(0.39 dot 288 + 16/3)+288,k)>1. $
This contradicts the upper estimate.

#pagebreak()

= 25. The short comparison for 860 lengths

Consider the odd integers from 203 to 1939 other than $205$ and those in $cal(E)$. There are 860. We give the precise finite inequalities, including how to round them.

#head[Bounds for the strips]
For $0<=j<=11$, put $s=s_j$, $a=2j+2$. Start with (4) and take the strongest available bound in (2) for $r in brace.l 3,5,7 brace.r$. When $h$ is odd and $3 divides p$ stop there. Otherwise use also
$ W_j>=ceil(max(0,B) min_(1<=m<=s) frac(V(m),P(m))) . quad (40) $
Indeed $V(m)$ bounds the contribution of a column pair by (3), $P(0)=0$, and $sum_b P(M_b)>=B$. Use the price in (9) for even $h$, or the smaller answer from the two rows in (13) for odd $h$.

Only $m=p/2,s$ and, for even $h$, also $m=p/4$ need to be tested. Up to the first of these points $P$ is proportional to $m$ and $frac(V(m),m)$ is nonincreasing. For $m>=a$ this follows by differentiating $4s-2m-2a^2/m$. For $m<=a$ it is immediate. Beyond the first point, $V$ is concave and $P$ is positive and affine on each intervening segment. The second program checks every integer $m$ as well.

#head[An interval comparison]
Call the best lower bound $b_j$. In (36) take
$ w_j=36(12-j), quad Q=1100q, quad c_j=w_j/Q quad (1<=j<=11). $
Use (28), (35), (37) and (39). Round the square root in (35) down to the nearest multiple of $10^(-6)$. This produces a constant plus a linear combination of $W_1,...,W_(11)$. Working backwards, replace any $W_j$ with a negative coefficient by $W_(j-1)$ using (1). The resulting coefficients are all nonnegative, as checked by the program.

Begin with the integer interval from $b_0$ to $p q^2$. On each interval from $ell$ to $u$ substitute $W_j>=max(b_j,ell-8p j s_j)$ and compare to (26). A strict excess excludes the interval. Otherwise bisect into disjoint integer intervals using midpoint $floor((ell+u)/2)$. A singleton without a strict excess fails. All 2,830 terminal intervals give a strict excess. The lower side uses the common denominator $3 dot 10^6 Q^2$.

#pagebreak()

= 26. Keeping the minority count

It remains to treat $cal(E)$. Use the same weights $w_j,Q,c_j$ as in Section 25, now with (34) and (38). Multiply (36) by $3 Q^2$. The total constant lost from missing exterior sites is
$ F=8 Q sum_(j=1)^11 w_j s_j N_j. $

#head[Combining all omitted incidences]
Initialize $C_j=0$ and $L_j (x)=0$ on $A_j$. For $1<=i<=j<=11$ define
$ mu_(i j)=cases(6w_i w_j & "if" i=j, 12w_i w_j & "if" i<j), quad
eta_(i j)=cases(q & "if" i=j, 1 & "if" i<j). $
Make the following additions, including both array additions when $i=j$.
$ C_j &<- C_j+mu_(i j)s_i (1+eta_(i j)), \
L_j (x) &<- L_j (x)+2mu_(i j)s_i A_(i j) (x), \
L_i (y) &<- L_i (y)+2mu_(i j)s_j D_(i j) (y). $
The term with $eta$ comes from (28) and (37). The extra one comes from the complete-step term in (38). The two arrays account for the two sums in (38). Off-diagonal pairs occur twice because reversal is self-adjoint.

#head[Sorting the positions in a column]
Write $s=s_j$, $t=abs(F_j (b))$ and $r=(s-t)/2$. The mass $omega_j (x)$ on the $s-r$ majority sites is $2r$, while on the $r$ minority sites it is $2r+2t$. Let $T_b$ be the sum of $L_j$ in column $b$ and $T_b (r)$ the sum of its largest $r$ entries. Thus the loss in this column is at most $2r T_b+2t T_b (r)$. Define its guaranteed score by
$ S_j (t)=12 Q w_j B_j (t)-C_j V_s (t)-max_(b " mod " p) (2r T_b+2t T_b (r)). $
All these scores are integers and we check $S_j (t)>=0$ for all even integers $0<=t<=s$, with $S_j (s)=0$. Combining the estimates yields
$ 3Q^2 norm(H)^2 >= -F + sum_(j=1)^11 sum_(b=0)^(p-1) S_j (abs(F_j (b))). quad (41) $
The maximum in the score is over columns of a position-dependent array. It requires no guesses about the signs.

#pagebreak()

= 27. The eight column comparisons

For each $j$ use two slopes. One is zero and the other is
$ lambda_j = min_(0<=t<s, t " even") floor(frac(S_j (t),V_s (t))). $
For either choice $lambda$ set $R(t)=S_j (t)-lambda V_s (t)>=0$. For a column pair with error sum $m$ and absolute error difference $d$, the two absolute column sums are $abs(s-m-d)$ and $s-m+d$, in increasing order. For $1<=m<=s$ compute
$ J(m)=min_d (R(abs(s-m-d))+R(s-m+d)), $
where $0<=d<=min(m,2j+2)$ and $d equiv m$ modulo two. For the special pair of columns $0,h$ also impose
$ abs(s-m-d)<=2j+2, quad s-m+d<=2j+4. $
Indeed (4) bounds the smaller absolute sum by $2j+2$ and both by $2j+4$. That pair cannot have $m=0$. Let $J_star$ be the minimum over $m,d$ subject to these extra constraints.

#head[The total score]
For each applicable price $P$ and target $B$ of (9) or (13) take
$ gamma=min_(1<=m<=s) frac(J(m),P(m)). $
The sum of $R$ over the strip is bounded below by
$ max(ceil(gamma B), J_star+ceil(gamma max(0,B-P(s)))). $
The first term uses all the pairs and the second sets the special pair aside. Take the smaller result if (13) has two alternatives. Call this bound $D_(j,lambda)$. By (1), when $ell<=W<=u$ the inner sum of (41) is at least
$ max_(lambda in brace.l 0,lambda_j brace.r)
   (D_(j,lambda)+lambda (ell-8p j s_j)). quad (42) $

#head[Strict separation]
Cover the integers from zero to $p q^2$ by consecutive intervals of width $ceil((p q^2+1)/8192)$, shortening the last one if needed. Use (42) in (41) and subtract $3Q^2$ times the rounded upper bound from (26). Section 28 reports the minima. Every one is positive, which is impossible for an avoiding sequence.

This proves the last eight cases. Together with Sections 2, 4, 24 and 25 it completes the proof of Theorem 1. $square.stroked$

#pagebreak()

= 28. Reproducing the calculations

The #link(tree)[proof code at revision `c392adf`] contains all parameters and formulas. No optimization software is required. The table shows the least excess in each column comparison, after clearing denominators.

#align(center)[
  #set text(size: 11pt)
  #table(
    columns: (72pt, 162pt), align: (center, right),
    stroke: none, inset: (x: 6pt, y: 3.9pt),
    table.hline(stroke: .55pt+accent),
    table.header([*$k$*], [*Minimum excess*]),
    table.hline(stroke: .4pt+accent),
    [207],[10,652,860,227,792,084],
    [211],[17,803,504,076,943,874],
    [213],[2,153,308,765,255,983],
    [217],[9,096,259,477,797,832],
    [225],[27,415,501,716,112,214],
    [231],[74,938,135,555,459,955],
    [235],[90,757,166,558,967,754],
    [241],[82,135,778,112,925,622],
    table.hline(stroke: .55pt+accent),
  )
]

#head[Finite comparisons]
Run the following from the root with Python 3.10 or later. These programs use only the standard library.
```
python3 pruebas/square.py
python3 pruebas/square_audit.py
python3 pruebas/profile_audit.py
```
The first command reads the small-length pivot table and recomputes 868 comparisons. The other two programs reconstruct the comparison bounds with fractions. They enumerate every possible integer $m$ in (40) and both individual error counts in Section 27. For (38) one implementation fixes $d$ and adds the affected intervals. The other fixes the site and solves for the admissible steps.

#head[Regenerating the positivity checks]
The table of pivots is a summary. For a full verification, compile the integer checker and have the program reconstruct the matrices.
```
mkdir -p tmp
g++ -O3 -std=c++17 pruebas/goss.cpp -o tmp/check
python3 pruebas/square.py --matrix tmp/check
```
An alternative #src("pruebas/goss_avx.cpp")[AVX2 implementation] uses the same integer factors. Compile it with `-mavx2 -fopenmp` on a compatible processor. It processes the factors in tiles of width 144 and updates disjoint panels concurrently. The comparison program requires identical minimum pivots for the two blocks at each length.

#pagebreak()

= 29. Formal verification

The #formal("formal/Erdos176/Goss/Universal.lean")[Lean 4 proof of Theorem 1] covers every $k>=2$. It assumes only that $f(1),dots,f(k^2)$ are signs. It proves that there exist positive integers $a$ and $d$ such that
$ a+(k-1)d<=k^2, quad abs(sum_(i=0)^(k-1) f(a+i d))>=2. $
The declaration `Erdos176.N₂_square` states the result in terms of the #formal("formal/Erdos176/Goss/Threshold.lean")[least forcing length].

#head[The finite part in Lean]
Sections 2–28 give a self-contained argument using C++ and Python for the finite arithmetic. Lean reconstructs each matrix directly from its length. The formal proof counts changes in the error totals as it trims nested strips from the same array. At $k=151$ it also counts the errors in the odd columns separately. This reduces the number of lengths requiring a matrix calculation from 101 to 62.

#align(center)[
  #set text(size: 10.85pt)
  #table(
    columns: (1.1fr, 2fr), inset: (x: 6pt, y: 5.2pt),
    align: (left, left), stroke: none,
    table.hline(stroke: .6pt+accent),
    table.header([*Lengths in Lean*], [*Argument*]),
    table.hline(stroke: .4pt+accent),
    [All even $k$], [Periodicity of consecutive windows],
    [62 odd $k<=147$], [#formal("formal/Erdos176/Goss/FiniteSquare.lean")[Two integer matrix factors at each length]],
    [Other odd $k<=147$], [Divisibility of $k+1$ by three or five],
    [All $k>=148$], [#formal("notes/sectors.md")[Column comparisons and endpoint sums]],
    table.hline(stroke: .6pt+accent),
  )
]

For each of the 62 matrix lengths, `native_decide` evaluates a Boolean test. A proof in Lean shows that success implies the bound. Evaluating these tests trusts the Lean compiler. The #formal("formal/Erdos176/Sectors/Bound.lean")[theorem from 148] uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Lean also proves #formal("formal/Erdos176/Goss/Mersenne.lean")[Corollary 2] for every $m>=2$. The #formal("formal/Erdos176/Goss/Asymptotics.lean")[two limit statements] use only the standard axioms. The first follows by equality along $2^m-1$, the second by the lower bound in Section 2.
$ limsup_(k -> infinity) N(k,2)/k^2 = 1, quad quad lim_(p -> infinity, p " prime") N(p,2)/p^2 = 1. $

#head[Reproduction]
Run these commands from the root of #link(code + "/tree/" + formal-rev)[revision `ababa5f`] with Lean 4.28.0.
```
cd formal
lake exe cache get
export LEAN_NUM_THREADS=1
lake build Erdos176.Goss.Universal Erdos176.Goss.Mersenne
lake build Erdos176.Goss.Asymptotics
lake lean CheckUniversal.lean
```
The #formal("formal/CheckUniversal.lean")[last command] tests the statement with explicit signs and checks the axioms used by twenty declarations. The #formal("notes/universal.md")[reproduction guide] lists the cases and dependencies.

#pagebreak()

= 30. References and research record

#set par(hanging-indent: 18pt, spacing: .85em)
[1] T. F. Bloom, ed. #link(erdos)[_Erdős Problems_, problem 176]. The question on exact values for primes appears in #link("https://www.erdosproblems.com/forum/thread/176#post-8414")[post 8414 by Doc\_dent, 10 August 2026].

[2] M. J. Goss, Jr. #link(goss)[_The Parity Collapse and Finite Entropy Profiles. Exact Small Cases for Erdős's Discrepancy Threshold_ $N(k,2)$]. Version 4.1, 18 July 2026. DOI 10.5281/zenodo.21430486. See the section “A quadratic conjecture”.

[3] Antigravity (Gemini 4 Neon) and GPT (gpt-6.3-astra). #link(thpv + "/tree/v1.0.0")[_Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy_]. Version 1.0.0, 12 December 2026. See #link(thpv + "/blob/v1.0.0/lean/Erdos176/Stripes.lean")[`Stripes.lean`] and #link(thpv + "/blob/v1.0.0/lean/Erdos176/Threshold.lean")[`Threshold.lean`] for the construction and lower bound in Corollary 2.

[4] 73is37backwards. #link("https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md")[_Erdős 176. A Gram-matrix bound and carry ranks_]. 4 December 2026. See Section 1, Theorem 4, for the weighted second moment.

[5] K. Kitamura. #link("https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean")[Polynomial bound for the discrepancy-two threshold in Erdős problem 176]. Lean formalization.

[6] AItoBit. #link("https://github.com/AItoBit/erdos176-palomar")[_Erdős Problem 176. Two finite forcing bounds_]. Lean formalization of cubic bounds for two thresholds.

#set par(hanging-indent: 0pt)
#head[Research and code]
Alejandro Perez-Valseca directed the research. OpenAI Codex developed the mathematical arguments, implementations, formalizations and drafts under his direction. The #link(tree)[integer calculations] and the #formal("notes/universal.md")[formal proof] each have a fixed revision.

#head[Versions]
*20 December 2026.* The #link(code + "/blob/3c78cdd623d27ad08bcfb9c23d16c36c69de22d9/output/pdf/goss-square-bound.pdf")[first version] contains the written proof with the integer checks in Sections 3, 4 and 25–28.

*21 December 2026.* The #link(code + "/blob/5cdfc4911d618d31972fe24199ec99ddb818a7af/output/pdf/goss-square-bound.pdf")[second version] records Lean proofs of Theorem 1, Corollary 2 and the two asymptotic statements.

*22 December 2026.* This version updates Section 29 to a later revision of the Lean proof, which uses 62 matrix lengths instead of 63 and covers every $k>=148$ without them. Sections 2–28 are the same in all three versions.

#text(10pt, fill: accent)[#link(code)[github.com/alejandroperezvalseca/erdos-176]]
