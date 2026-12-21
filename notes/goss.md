# An explicit quadratic test for Goss's conjecture

Alejandro Perez-Valseca · 20 December 2026 · [Verification code](../pruebas/goss.cpp) · [Spanish notes](../notas/goss.md)

[M. J. Goss, Jr.](https://zenodo.org/records/21430486) conjectures that $N(k,2)\le k^2$ for every $k\ge2$. Here we prove the even case directly, reduce all odd lengths $k\ge11$ to explicit sufficient matrix inequalities, and give reproducible finite checks. The [proof for all lengths](square.md) uses these matrices in the finite range only. The [recorded checks](../resultados/goss.txt) cover all odd lengths through 201 as well as 205, 207, 211, 213, 217, 225, 231, 235 and 241. The last eight give a [second proof](square.md#6-an-alternative-with-109-matrices) at every length handled by the [column calculation](profile.md). The lower bound for [one less than a power of two](../RESULTS.md#the-counterexample) then gives $N(63,2)=3969$ and $N(127,2)=16129$.

The [column argument](edges.md) proves the conjecture for every $k\ge226$. It builds on the [centered tests](center.md) on nested strips. The [interlaced version](odd.md) gives earlier cutoffs for seven families. The [stability argument](stability.md) gives $k^2+\lfloor5\sqrt k\rfloor$ for all lengths and $k^2$ under an arithmetic condition. For every odd $k\ge3$ the [pair-counting proof](four.md) gives $N(k,2)\le k^2+(k-1)/2$. The [earlier block proof](linear.md) and [quartic weight](quartic.md) use different methods.

Use positions $0,\ldots,n-1$ where $n=k^2$. For positive $d$ and $0\le a\le n-1-(k-1)d$, put

```math
S(a,d)=\sum_{j=0}^{k-1}x_{a+jd}.
```

## Even lengths

For even $k$, avoidance would make every sum zero by parity. Subtracting consecutive windows of step one gives $x_{i+k}=x_i$ whenever both positions lie in the string. The positions $0,k,\ldots,(k-1)k$ must then all have the same sign, a contradiction. This consequence of Spencer's stronger result also has a [direct Lean proof](../formal/Erdos176/Goss/Reduction.lean).

## The first choice of weights for odd lengths from 11 onwards

Let $h=(k+1)/2$ and $`b_i=\min(i+1,k-1,n-i)+k\,\mathbf{1}_{h\mid i}`$. For a real vector $x$, define

```math
Q_k(x)=2\sum_{d=1}^{k}\sum_{a=0}^{n-1-(k-1)d} S(a,d)^2
+(k-3)S(0,k+1)^2-\sum_{i=0}^{n-1} b_i x_i^2.
```

**Lemma.** Nonnegativity of $Q_k$ on all integer vectors implies $N(k,2)\le k^2$.

**Proof.** Steps 1 through $k$ admit $(k^3+k)/2$ progressions. Only the start zero is possible at step $k+1$. The sum of the progression weights is $k^3+2k-3$. Counting the nested intervals in the minimum and the multiples of $h$, including zero, gives

```math
\sum_i b_i=\sum_{t=0}^{k-2}(k^2-2t)+k(2k-1)=k^3+2k-2.
```

On an avoiding string each squared sum would be one, since $k$ is odd. This gives $Q_k(x)=-1$, proving the lemma.

The [Lean reduction](../formal/Erdos176/Goss/Reduction.lean) starts at one, counts the nested intervals directly, and uses the standard mathlib axioms. The [four smaller odd cases](../formal/Erdos176/Goss/Small.lean) use native computation. The theorem `of_large_odd` displays the remaining hypothesis explicitly. A [separate Lean theorem](../formal/Erdos176/Goss/Initial.lean) proves the conjecture for every $2\le k\le31$ by constructing the two factors directly at each of the fifteen odd lengths.

### A second choice of weights

For odd $k\ge7$ we can instead use

```math
b_i'=\min(i+1,k-2,n-i)+\frac{3k-1}{2}\,\mathbf{1}_{h\mid i},\qquad
w'=\frac{3k-13}{2}
```

with $w'$ in place of $k-3$ at step $k+1$. The ordinary progressions still have weight two. Removing the innermost interval and increasing the weight on multiples of $h$ changes the diagonal mass by

```math
-(k^2-2(k-2))+\frac{k-1}{2}(2k-1)=\frac{k-7}{2}=w'-(k-3).
```

Thus the new quadratic form also evaluates to $-1$ on any avoiding string. The [Lean reduction](../formal/Erdos176/Goss/Variant.lean) checks this implication. The [shared C++ weights](../pruebas/goss_form.hpp) switch to this version at $185$, where the first choice gave an inconclusive pivot test. Both variants require an independent positivity check at each length.

### Why the last step matters

Step $k+1$ first fits at $k^2$. Without it, let $z_i=\exp(2\pi\mathrm{i}i/(k+1))$. Every allowed progression of $k$ unit vectors has sum of norm one, by adding one term and summing a geometric series. A positive semidefinite certificate using only those progression squares and the coordinate squares could not give a contradiction. Evaluate it on the real and imaginary parts and add the two results. At step $k+1$ the same vector is repeated $k$ times, breaking the obstruction.

The extra diagonal weight is placed on that progression and its midpoints. The formula grew out of numerical experiments with unit vectors. Verification uses only explicit integers.

## The four small odd lengths

Set $`c_i=\min(i+1+e,B,n-i+e)+C\,\mathbf{1}_{h\mid i}`$, $M=\sum_i c_i$ and $P=k^3+k+w$.

| $k$ | $B$ | $C$ | $e$ | $w$ |
|---:|---:|---:|---:|---:|
| 3 | 5 | 3 | 0 | 2 |
| 5 | 10 | 3 | 0 | 2 |
| 7 | 18 | 13 | 1 | 4 |
| 9 | 10 | 7 | 1 | 4 |

Use weight $2M$ for the ordinary progressions, $wM$ for the last step, and subtract diagonal $P c_i$. The checker proves strict positive definiteness. Avoidance would give value zero on a nonzero vector. In the original Lean computation for the four smallest odd lengths, one more unit is subtracted at each diagonal before scaling, which gives a strict negative target for the [absolute residual test](../formal/Erdos176/Cert/Check.lean).

## A Lean proof of the matrix criterion

The theorem [`Pivots.of_matrix`](../formal/Erdos176/Goss/Diagonal.lean) works at **any odd length $k\ge3$**. Its hypothesis is that both reflection blocks of the specified integer matrix admit factors satisfying [`Accepted`](../formal/Erdos176/Goss/Pivots.lean). Its conclusion is `ForcesTwo (k^2) k`. The proof uses the standard mathlib axioms.

1. [Gram.lean](../formal/Erdos176/Goss/Gram.lean) forms the matrix from the occurrences of a site in each progression and proves that its quadratic form gives precisely the weighted sum of squares minus the diagonal on a signing. [Slots.lean](../formal/Erdos176/Goss/Slots.lean) proves the interval formula for its entries, including nondivisible spacings, the diagonal and the final progression.
2. [Reflection.lean](../formal/Erdos176/Goss/Reflection.lean) pairs reflected coordinates without fractions. Twice the original form is the sum of the two block forms evaluated on the pairwise sums and differences. The unpaired middle sign gives a nonzero coordinate in the larger block.
3. [Pivots.lean](../formal/Erdos176/Goss/Pivots.lean) proves the signed rounding error bound with ties towards zero. It also proves that later rows leave previous residual entries unchanged. The resulting lower bound for a block $A$ at positive integer scale $s$ is
   `s * value n A x ≥ ∑ i ∈ range n, (x i)^2` for every integer vector $x$.
4. [Criterion.lean](../formal/Erdos176/Goss/Criterion.lean) derives a contradiction even when the diagonal mass exactly equals the total progression weight. [Diagonal.lean](../formal/Erdos176/Goss/Diagonal.lean) verifies the four small choices and the two formulas for all larger odd lengths.

The hypothesis refers to the entire sequence of factors, including the pivot and rounding equations at each step. The two numbers in a row of [the table](../resultados/goss.txt) summarize the run. The computations for the paper reconstruct the factors in C++ and check their integer ranges there. Neither the C++ implementation nor its output is imported as an axiom.

~~~sh
cd formal
lake build Erdos176.Goss.Diagonal Erdos176.Goss.Slots
~~~

## Running the proof in Lean

[`Pivots.replay_sound`](../formal/Erdos176/Goss/Replay.lean) proves that a successful execution of `replay k` implies the square bound at any odd $k\ge3$. The [shared formulas](../formal/GramArithmetic/Base.lean) define both reflection blocks and the tie rule for signed quotients. The [arithmetic loops](../formal/GramArithmetic.lean) use unbounded integers. In the inner product they accumulate the positive and negative contributions as natural numbers and subtract once.

The verifier first produces a candidate triangular factor for each block. It then checks all the pivot and rounding equations against the original entries. The soundness proof works with **any** candidate, so it does not depend on the method used to generate the factor. The [range lemmas](../formal/Erdos176/Goss/Bounded.lean) also show how the square budgets bound the signed factors and every partial dot product in the integer algorithm, regardless of accumulation order.

The general soundness theorem uses just `propext`, `Classical.choice` and `Quot.sound`. The [batch calculation](../formal/Erdos176/Goss/Extended.lean) at 33, 35, 37 and 39 uses `native_decide` and therefore also trusts Lean's compiler. Together with [the first cases](../formal/Erdos176/Goss/Initial.lean) it gives `Goss.through39`. These theorems use no files of numerical results.

~~~sh
cd formal
lake build Erdos176.Goss.Replay Erdos176.Goss.Bounded
lake build Erdos176.Goss.Extended
~~~

The [optional proof at 63](../formal/Erdos176/Goss/SixtyThree.lean) combines the replay with [the lower bound](../formal/Erdos176/Mersenne.lean). It gives `Erdos176.exact63`, namely `ForcesTwo n 63 ↔ 3969 ≤ n` for all $n$. This larger check can take several minutes. From the formal directory run `lake build Erdos176.Goss.SixtyThree`.

For a diagnostic comparison, [`CheckPivots.lean`](../formal/CheckPivots.lean) computes the two minimum pivots for each odd length from 3 through 33, then compares them to the published table. From the same directory run `lake lean CheckPivots.lean`.

## A faster matrix check in Lean

The [single-pass computation](../formal/GramArithmetic/Steps.lean) builds the two triangular factors directly from the length. It lists the admissible steps once per distance, writes each new entry as four bytes, and tests that the stored value reads back as the prescribed integer. The [prefix proof](../formal/Erdos176/Goss/Prefix.lean) shows that later appends preserve all previous entries and dot products. The [column invariant](../formal/Erdos176/Goss/Stream.lean) records all the pivot and rounding equations.

Only the dot products use machine arithmetic. The [word calculation](../formal/Erdos176/Goss/Word.lean) proves that each result is the integer dot product reduced modulo $2^{64}$. On completion the checker bounds the squared norm of every column by $2^{62}-1$, using unbounded integers. The [budget argument](../formal/Erdos176/Goss/Bounded.lean) then bounds every prefix dot product in absolute value by the same number. Thus each signed result is exact, even for the earlier dots used while building a column.

The [soundness theorem](../formal/Erdos176/Goss/Certification.lean) proves that a successful run implies `ForcesTwo (k^2) k` for any odd $k\ge3$. The theorem uses only the standard mathlib axioms. The [optional computation for 41 through 207](../formal/Erdos176/Goss/Through207.lean) uses `native_decide` and hence trusts the Lean compiler. It proves `Goss.through207` and supplies a second Lean proof of the upper bound at 63. Its separate matrix calculations at [201](../formal/Erdos176/Goss/Cases/K201.lean), [205](../formal/Erdos176/Goss/Cases/K205.lean) and [207](../formal/Erdos176/Goss/Cases/K207.lean) give another check on the analytic argument. The [exact Mersenne theorem](../formal/Erdos176/Goss/Mersenne.lean) uses the range through 63 and the standalone computation at 127. From 255 onward the [analytic argument](quartets.md) supplies the bound.

The [universal theorem](../formal/Erdos176/Goss/Universal.lean) combines [the analytic proof from 152](charges.md) with [63 matrix calculations](../formal/Erdos176/Goss/FiniteSquare.lean) at smaller lengths. The larger matrix checks are independent of this proof. See [the full build and axiom check](universal.md).

A [standalone computation at 127](../formal/Erdos176/Goss/OneTwentySeven.lean) gives `Erdos176.exact127`, or `ForcesTwo n 127 ↔ 16129 ≤ n` for all $n$. The only numerical input to the upper bound is the length. The lower bound comes from the earlier [stripe construction](../RESULTS.md#the-counterexample).

~~~sh
cd formal
lake build Erdos176.Goss.Certification
lake build Erdos176.Goss.Through207
lake build Erdos176.Goss.OneTwentySeven
lake build Erdos176.Goss.Mersenne
lake lean CheckPacked.lean
~~~

The [diagnostic](../formal/CheckPacked.lean) compares 21 pairs of minimum pivots at the odd lengths from 3 to 39 and at 47 and 63. It also checks all 18 blocks through length 19 with a separate pass over the constructed factors. In each block, deleting the last column's entries and changing the initial pivot are tested separately. The two-pass checker rejected all 36 corrupted tables. The proof files do not read this diagnostic or any pivot table.

The computations at [121](../formal/Erdos176/Goss/Cases/K121.lean), [123](../formal/Erdos176/Goss/Cases/K123.lean) and [125](../formal/Erdos176/Goss/Cases/K125.lean) have separate modules so each result is saved as it finishes. The theorem through 127 then uses the existing standalone proof at that length.

### Four columns at a time

From 149 onward the [short divisor theorem](../formal/Erdos176/Cycle/Bound.lean) supplies the bound whenever $3$ divides $k+1$. For example, 149 and 155 use this theorem directly.

Beginning with the [lengths 105 to 111](../formal/Erdos176/Goss/Through111.lean), the calculation uses [a four-column loop](../formal/GramBatch.lean). Each completed column supplies one common factor in four dot products. The last few entries of the group depend on one another, so the algorithm finishes these in order.

The proofs cover [the four dot products](../formal/Erdos176/Goss/BatchDots.lean), [signed division and rounding](../formal/Erdos176/Goss/BatchEntry.lean), [the common prefix of the four columns](../formal/Erdos176/Goss/BatchGroup.lean) and [the final matrix criterion](../formal/Erdos176/Goss/BatchProof.lean). The range checks ensure the scaled entry and the signed dot product each have magnitude below $2^{62}$. The difference therefore fits in a signed 64-bit word. Ties still round towards zero. The soundness theorem uses the standard mathlib axioms. The concrete evaluations use `native_decide`.

For a separate [diagnostic](../formal/CheckBatch.lean), run `lake lean CheckBatch.lean` in the formal directory. It compares all bytes of the two triangular tables with the single-column calculation at every odd length from 3 to 39. It checks all 22 pairs of minimum pivots at those lengths and at 47, 63 and 79 against the C++ results. It also tests the rounding rule and out-of-range inputs.

### Running longer calculations separately

Starting with $k=129$, each [numerical theorem](../formal/Erdos176/Goss/Cases/K129.lean) imports a [small input module](../formal/Erdos176/Goss/Input.lean) with the weight formulas and the four-column computation. It needs no precomputed factors. The [agreement proof](../formal/Erdos176/Goss/InputProof.lean) identifies those formulas with the two quadratic forms for all odd $k\ge11$. This lets Lean finish a numerical calculation without keeping the imports of the proof of the matrix criterion in memory. Each completed length can be reused by later builds.

## Reproducible integer verification

The [C++ checker](../pruebas/goss.cpp) needs no data files. Run it at a single odd length or on an inclusive range of odd endpoints.

~~~sh
mkdir -p tmp
g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/check-goss
tmp/check-goss 3 201
~~~

For any additional rows beyond the consecutive range, pass the desired odd length as a single argument. Each line gives $k$ and the two minimum integer pivots defined below. An error is inconclusive. The [Python checker](../pruebas/goss_directo.py) independently enumerates the progressions by endpoints and uses conservative Schur complements on the full matrix. It uses only the standard library and is slower. We also ran this check for all odd lengths through 31 and for $k=63$. At 63 all 3,969 pivots in the full matrix were positive, with minimum 25,112,080,695.

~~~sh
python3 pruebas/goss_directo.py 3 5 7 9 11 13 15
~~~

### Matrix construction and reflection

Let $A$ represent the form. Given $d\le k$ and $j=i+rd$, $0\le r\le k-1$, the possible positions of $i$ within a progression containing $i,j$ are exactly the integers in

```math
\left[\max(0,k-1-\lfloor(n-1-i)/d\rfloor),\;\min(k-1-r,\lfloor i/d\rfloor)\right].
```

Count these positions, multiply by the weight and include the case $r=0$. Add the final progression and subtract the diagonal.

Reflection $i\mapsto n-1-i$ preserves $A$. The symmetric and antisymmetric parts of a vector have no cross term. For $m=(n-1)/2$ the two blocks have entries $A_{ij}\pm A_{i,n-1-j}$ for $i,j<m$. The symmetric block also has a final column $2A_{im}$ and last diagonal entry $2A_{mm}$. To see this, give a symmetric vector coordinates $y_i$ in the first half, $2y_m$ at its centre, and the reflected coordinates in the last half. Evaluate the original form and divide by two. The antisymmetric block uses central coordinate zero.

### Integer positivity test

Multiply each block by the largest positive integer making the absolute value of every entry at most $2^{62}-1$. For a block of size $s$, set $R=(s-1)2^{30}+1$. At each stage require that the next diagonal $a$ exceeds $R$. Take $p=\lfloor\sqrt{a-R}\rfloor$. Subtract the outer product of a vector with itself, using zero entries in preceding positions, pivot $p$ and the rest of the column divided by $p$ and rounded to the nearest integer. Later stages leave that row and column unchanged.

The final residual has diagonal at least $R$ and off-diagonal entries of absolute value at most $p/2\le2^{30}$. The inequality $2|uv|\le u^2+v^2$ proves strict positive definiteness. Adding the outer products back preserves it.

The program checks that each factor entry has magnitude below $2^{31}$ and that the accumulated squares in any coordinate are bounded by the initial diagonal. Cauchy-Schwarz bounds every partial sum of products by $2^{62}-1$ in absolute value. The difference from the initial entry fits a signed 64-bit integer. Before rescaling, the input limit $k\le401$ keeps the construction within range even in the four exceptional cases.

The checker stores only the upper triangle of one reflection block at a time. A block of size $s$ needs $4s(s+1)$ bytes plus row metadata and temporary vectors. It computes up to 64 factors in each panel and applies them to the remaining rows four at a time, keeping the order of the integer updates unchanged.

### Tiled integer verification

The [AVX2 implementation](../pruebas/goss_avx.cpp) and the portable implementation share the [same form](../pruebas/goss_form.hpp). They compute the same integer factors. The tiled program first finds the largest diagonal and checks every entry against that bound while assembling its row. It stops if the bound fails. On success the scale is therefore the same as in the portable program.

The algorithm stores the 32-bit factors and generates the 64-bit matrix in groups of 144 rows. For each group it subtracts products of earlier factors in blocks, solves the diagonal block, and processes disjoint groups of columns in parallel. Each vector instruction multiplies signed 32-bit entries to obtain signed 64-bit products. The same bound on partial sums applies to every order of these products. There is no floating-point arithmetic.

~~~sh
g++ -O3 -mavx2 -fopenmp -std=c++17 pruebas/goss_avx.cpp -o tmp/check-avx
OMP_NUM_THREADS=3 tmp/check-avx 3 63 > tmp/tiles.txt
head -31 resultados/goss.txt | diff -u - tmp/tiles.txt
~~~

Adding `-DGOSS_AUDIT` rebuilds the two blocks after factorization and checks each entry of the residual using scalar integers. This much slower check was run for all odd lengths from 3 through 63. We also compared the minimum pivots of both implementations at 101.
