# Discrepancy on fixed-length progressions, sharp leading term and exact thresholds

Alejandro Perez-Valseca · 21 December 2026 · [Paper (PDF)](output/pdf/goss-square-bound.pdf) · [Source and section guide](paper/README.md) · [Versión en español](README.es.md)

Let $N(k,\ell)$ be the least length such that every string of signs of that length has an arithmetic progression of $k$ terms with positive common difference and absolute sum at least $\ell$. This is the notation of [Erdős problem 176](https://www.erdosproblems.com/176). The [prime formula proposed in the discussion](https://www.erdosproblems.com/forum/thread/176#post-8414) predicts $N(p,2)=p(p-1)+2$ for all primes $p\ge11$.

The [proof of Goss's conjecture](notes/square.md) gives **$N(k,2)\le k^2$ for every $k\ge2$**. With the [known stripe construction](#the-counterexample), it gives **$N(2^m-1,2)=(2^m-1)^2$ for every $m\ge2$**, including $N(255,2)=65\,025$, $N(511,2)=261\,121$ and $N(1023,2)=1\,046\,529$.

The [formal proof of sharpness](formal/Erdos176/Goss/Asymptotics.lean) gives $\limsup_{k\to\infty}N(k,2)/k^2=1$ and convergence of $N(p,2)/p^2$ to one through the primes. See [the two estimates](notes/universal.md#5-the-leading-constant).

The paper's proof below 1940 uses an [integer matrix test](notes/goss.md) at 101 odd lengths, [column scores](notes/profile.md) at eight and a [short comparison](notes/square.md#3-short-comparison) at 860. A [second route](notes/square.md#6-an-alternative-with-109-matrices) replaces all eight column scores with the same matrix test, bringing the count to 109. The [universal Lean proof](formal/Erdos176/Goss/Universal.lean) covers every $k\ge2$. The [reproduction guide for Lean](notes/universal.md) includes an axiom check. All 1,724 lengths in the original list are now covered with the three standard mathlib axioms. From 148 onward the [analytic proof](formal/Erdos176/Sectors/Bound.lean) combines [odd column counts](notes/sectors.md), [the sum over paired endpoints](notes/charges.md), [the change in error counts across strips](notes/layers.md), [the balance of two columns](notes/bias.md), [a bound from the first shift](notes/coupling.md), [two thresholds for the change count](notes/truncation.md), [a sharper count of the opposite steps](notes/restore.md), [two interlaced diagonals](notes/interlace.md), [the four-shift count](notes/quartets.md), [a finite average](notes/projection.md), [the two orientations](notes/mirror.md), [a sharper count near the ends of the diagonal](notes/trim.md), [the alternating sum of one diagonal](notes/twist.md) and [a projection after subtracting the average of the end slots](notes/residual.md) using only the standard mathlib axioms. The bounds for $k+1$ divisible by $3,5,7$ start at $95,129,153$, respectively. The universal Lean proof uses native matrix tests at 62 odd lengths below 148. The [reproduction guide](notes/square.md#5-reproduction) distinguishes recalculating the matrix pivots from reading the saved table.

**The linear term along the primes.** For a set of primes of relative density one we obtain $N(p,2)=p^2-p+O(p^{99/100})$. The [argument](notes/second-order.md) uses columns modulo $k$ and $k+1$. The [finite theorem in Lean](formal/Erdos176/Linear/Bound.lean) gives $N(k,2)\le k(k-1)+\lceil k/H\rceil$ for $H\ge10000$, odd $k\ge H^{100}$ and an odd divisor $3\le r\le H$ of $k+1$. The [elementary counting argument](notes/sieve.md) gives at most $O(X/(\log X)^2)$ exceptions up to $X$. [Lean checks the relative density statement](formal/Erdos176/Sieve/Primes.lean). The constant term is still open.

**Among primes $p\ge11$, the first exception to the prime formula is 31. The formula predicts 932 and the exact answer is 961.** The counterexample takes only a few lines to check. The upper bound and the minimality claim use additional integer certificates.

The [stability theorem](notes/stability.md) gives $N(k,2)\le k^2+\lfloor5\sqrt k\rfloor$ for every $k\ge2$. It gives $N(k,2)\le k^2$ itself whenever $k+1$ has an odd divisor $r>1$ with $100r^2\le k$, a condition of natural density one. The leading coefficient is sharp by the construction below.

The [interlaced columns argument](notes/odd.md) gives seven earlier cutoffs. For instance, if $3\mid k+1$ it suffices to have $k\ge292$. [Lean checks the seven families](formal/Erdos176/Odd/Special.lean) by kernel reduction.

Lean checks [both finite stability results](formal/Erdos176/Stability/Bound.lean). The [pair count](notes/four.md) gives the complementary bound $N(k,2)\le k^2+\lfloor k/2\rfloor$. Its [formal proof](formal/Erdos176/Four/Bound.lean) covers odd $k\ge33$ by pair counting, the smaller odd lengths by native computation, and every even length by periodicity.

## The counterexample

The [stripe construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Stripes.lean) and its [lower bound for every Mersenne length](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) are due to [*Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy*, v1.0.0, 12 December 2026](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0). The Lean theorems there are `stripe_balance`, `mersenne_witness` and `mersenne_lower`. The same work proves $N(k,2)\le18k^2$. We use its lower bound to disprove the [prime formula](https://www.erdosproblems.com/forum/thread/176#post-8414) at 31 and combine it with the upper bounds here to get [equality on the entire family](formal/Erdos176/Goss/Mersenne.lean).

Put $q=2^m$ and $k=q-1$, with $m\ge2$. Repeat a block of $q/2$ plus signs followed by $q/2$ minus signs. Take its first $k^2-1=(k-1)q$ positions. Every $k$-term progression in this interval has step $d$ with $1\le d < q$.

Extend the progression by one term in the infinite periodic string. Write $d=2^s u$ with $u$ odd. Partition its $q$ terms into $2^s$ consecutive groups of $2^{m-s}$ terms. In each group the two halves cancel term by term, since corresponding positions differ by

```math
2^{m-s-1}d=2^{m-1}u\equiv q/2\pmod q.
```

Removing the auxiliary term leaves a sum of $1$ or $-1$. Thus **$N(2^m-1,2)\ge (2^m-1)^2$**. In particular $31$ is prime and $961>932$. The same obstruction applies to every Mersenne prime in the stated range, with no assumption that there are infinitely many such primes.

The [standalone Lean file](pruebas/Contraejemplo31.lean) checks the refutation using only Lean 4.28.0 and its standard library. The [general proof](formal/Erdos176/Mersenne.lean) uses mathlib. Earlier examples of the two opposite halves for $k=3,7,15$ appear in [Lystad's data](https://zenodo.org/records/21840279).

## Exact thresholds

| Prime | Prediction | Exact threshold | Upper certificate | Lean theorem |
|---:|---:|---:|---|---|
| 11 | 112 | 112 | [weights](resultados/cota11paridad.txt) | [exact11](formal/Erdos176/SmallPrimes.lean) |
| 13 | 158 | 158 | [weights](resultados/cota13paridad.txt) | [exact13](formal/Erdos176/SmallPrimes.lean) |
| 17 | 274 | 274 | [weights](resultados/cota17paridad.txt) | [exact17](formal/Erdos176/SmallPrimes.lean) |
| 19 | 344 | 344 | [weights](resultados/cota19paridad.txt) | [exact19](formal/Erdos176/Nineteen.lean) |
| 23 | 508 | 508 | [weights](resultados/cota23paridad.txt) | [exact23](formal/Erdos176/TwentyThree.lean) |
| 29 | 814 | 814 | [weights](resultados/cota29paridad.txt) | [exact29](formal/Erdos176/Initial.lean) |
| 31 | 932 | 961 | [weights](resultados/cota31.txt) | [exact31](formal/Erdos176/ThirtyOne.lean) |

For the first six rows the [known prime lower bound](formal/Erdos176/PrimeLower.lean) gives a colouring on $p(p-1)+1$ points. In the $p$ columns modulo $p$, alternate signs in the unique column of length $p$ and assign equal numbers of constant plus and constant minus columns to the rest. A step smaller than $p$ visits every column. Step $p$ fits only in the long column. Larger steps do not fit. Consequently $p(p-1)+2\le N(p,2)\le p^2$ for all odd primes, so $N(p,2)/p^2$ tends to one along the primes. For 31 use the construction above. The theorem [first_counterexample](formal/Erdos176/Initial.lean) combines the six earlier thresholds with the counterexample at 31.

The values for 11, 13 and 17 were already reported by [T. Alexander Lystad](https://zenodo.org/records/21840279) and [Leo Y. Zhang](https://github.com/Leo-Y-Zhang/DiscrepancyRecords). The lower witness for 19 and an earlier SAT approach are documented in [Yotam Manor's project](https://github.com/yotammanor/erdos-176-n19). See also [OEIS A398541](https://oeis.org/A398541).

### How the upper certificates work

Assume a sign vector $x$ avoids discrepancy two. Every progression has odd length in the table, so its indicator $v$ satisfies $(v^t x)^2=1$. The same holds for each coordinate vector. Any additional integer vector with odd coordinate sum satisfies $(v^t x)^2\ge1$. Give these additional vectors negative weights. The first two families may have weights of either sign. Then

```math
Q=\sum_v w_v vv^t,\qquad x^tQx\le \sum_v w_v.
```

The checker subtracts integer outer products to produce $Q=LL^t+E$. Necessarily $x^tQx\ge-\sum_{i,j}|E_{ij}|$. Each certificate contradicts this inequality. For 31 the sum of weights is $`-42\,914\,536\,388\,245`$, while the residual sum of absolute values is $`364\,291\,483\,448`$. No extra odd vectors are needed for this case. [Details and file format](notas/certificado.md) · [Lean proof of sufficiency](formal/Erdos176/Cert/Forms.lean)

## Reproduce the checks

Run from the root of a fresh checkout. The C++ checker uses checked integer arithmetic. The Python checkers use arbitrary-precision integers. Neither needs the numerical optimizer.

~~~sh
python3 pruebas/mersenne.py
mkdir -p tmp
g++ -O2 -std=c++17 pruebas/primos.cpp -o tmp/check
tmp/check
python3 pruebas/independiente.py
~~~

For a second upper-bound check with conservative rounding of Schur complements, run

~~~sh
for k in 11 13 17 19 23 29; do
  python3 pruebas/certificado_paridad.py "resultados/cota${k}paridad.txt"
done
python3 pruebas/certificado_entero.py resultados/cota31.txt
~~~

With Lean 4.28.0 and Lake installed, the first command below is sufficient for the counterexample. The remaining commands build the entire project with pinned dependencies.

~~~sh
lean pruebas/Contraejemplo31.lean
cd formal
lake exe cache get
lake build
~~~

The standalone proof depends only on propext and Quot.sound. The general Mersenne lower bound and the [classification of finite words with short periods](formal/Erdos176/Period/Finite.lean) use standard mathlib axioms. The finite computations for the universal result, the small exact thresholds and minimality additionally rely on native_decide and hence on the Lean compiler. The build reports the axioms. The numerical search proposes weights only.

## Goss's conjecture

The [explicit quadratic test](notes/goss.md) works through $k=201$ and at $205$ by [integer verification](pruebas/goss.cpp), giving **$N(63,2)=3969$** and **$N(127,2)=16129$** together with the lower construction. Run the program on the odd lengths and compare its output with the [recorded pivots](resultados/goss.txt).

At 127, [the standalone Lean proof](formal/Erdos176/Goss/OneTwentySeven.lean) proves `ForcesTwo n 127 ↔ 16129 ≤ n`. The [single-pass computation](notes/goss.md#a-faster-matrix-check-in-lean) extends the [separate computation through 207](formal/Erdos176/Goss/Through207.lean). At 63, [a separate Lean theorem](formal/Erdos176/Goss/SixtyThree.lean) proves `ForcesTwo n 63 ↔ 3969 ≤ n` for all $n$, using the [native replay](notes/goss.md#running-the-proof-in-lean) for the upper bound. An [independent Python calculation](pruebas/goss_directo.py) checks all 3,969 pivots without using reflection.

In particular, 127 is another prime counterexample. The proposed formula gives 16004. The [direct lower-bound check](pruebas/mersenne.py) tests all 1,024,128 progressions in the length-16128 witness, with 512,064 sums of each sign. The upper bound at 127 uses the integer checker. The Lean proof of the lower construction applies for every exponent.

~~~sh
mkdir -p tmp
g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/check-goss
python3 pruebas/square.py --matrix tmp/check-goss
~~~

For odd $k\ge11$, set $n=k^2$, $h=(k+1)/2$ and $S(a,d)=\sum_{j=0}^{k-1}x_{a+jd}$ with indices from zero. It suffices to show

```math
2\sum_{d=1}^{k}\sum_{a=0}^{n-1-(k-1)d} S(a,d)^2 + (k-3) S(0,k+1)^2
\ \ge\ \sum_{i=0}^{n-1} \left(\min(i+1,k-1,n-i)+k\,\mathbf{1}_{h\mid i}\right)x_i^2.
```

Indeed, if a signing avoided discrepancy two, the left side would be $k^3+2k-3$ and the right side $k^3+2k-2$. This gives a gap of exactly one. [Lean checks the implication and handles every even length](formal/Erdos176/Goss/Reduction.lean). It also [handles 3, 5, 7 and 9](formal/Erdos176/Goss/Small.lean). For [the proof through 31](formal/Erdos176/Goss/Initial.lean), Lean reconstructs the factors at all fifteen odd lengths. This step is independent of the stronger prime certificates. The [executable matrix proof](notes/goss.md#running-the-proof-in-lean) extends this range to [39](formal/Erdos176/Goss/Extended.lean). The [universal proof](notes/square.md) needs this particular matrix inequality only through $183$. It switches weights at $185$ and uses column arguments for the infinite range.

## A separate formal bound

For $k\ge3$ the [quartic weight argument](notes/quartic.md) gives $N(k,2)\le \lceil9(k^2-1)/5\rceil-1$. The argument uses the [weighted second moment](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md) with a different weight and a joint positivity lemma for pairs of slots with the same separation. The [algebra check](pruebas/quartic.py) uses the degree bounds and all 588 coefficients of five polynomials in the binomial basis.

The [formal proof](formal/Erdos176/Quartic/Bound.lean) uses exact quadrature over the rationals. The finite-string theorem [threshold_two_quartic](formal/Erdos176.lean) depends only on the standard mathlib axioms.

## Scope and attribution

The [short-period theorem](notas/periodos.md) classifies avoiding words at length $k(k-1)+2$ with odd $k\ge7$ and period $T\le2k$. Such a word exists exactly when $k+1$ is a power of two. Then $T=k+1$ and the two halves of the period are opposite. Longer periods require other arguments.

The [quadratic upper bound conjectured by M. J. Goss, Jr.](https://zenodo.org/records/21430486) holds with $N(k,2)\le k^2$ for every $k\ge2$. The lower bound above shows this is sharp infinitely often. The [general bounds in this project](README.es.md#cotas-generales) are separate from the prime formula. [AItoBit](https://github.com/AItoBit/erdos176-palomar) gives Lean proofs of two cubic bounds, including $N(k,2)\le50k^3$. The original questions on exponential bounds, earlier work and their verification status are discussed [here](README.es.md#qué-estaba-resuelto).

This research was developed under the direction of Alejandro Perez-Valseca. OpenAI Codex developed the mathematical arguments, computations, Lean proofs and drafts.
