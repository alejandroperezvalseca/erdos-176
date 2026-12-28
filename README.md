# Erdős 176 · Discrepancy on arithmetic progressions of fixed length

Alejandro Perez-Valseca · [Mathematical results](RESULTS.md) · [Lean 4 proofs](formal/Erdos176.lean) · [Español](README.es.md)

**The square bound for discrepancy two.** We give a [computer-assisted proof](notes/square.md) of [Matthew J. Goss, Jr.'s conjecture](https://zenodo.org/records/21430486). In any string of $k^2$ signs one can select $k$ equally spaced positions whose sum has absolute value at least two. The [earlier stripe construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) shows that the bound is sharp one below every power of two.

```math
\boxed{N(k,2)\le k^2\quad(k\ge2),\qquad N(2^m-1,2)=(2^m-1)^2\quad(m\ge2).}
```

[Read the paper (PDF)](output/pdf/goss-square-bound.pdf) · [Proof guide](notes/square.md) · [Universal theorem in Lean](formal/Erdos176/Goss/Universal.lean) · [Rebuild the proof](notes/universal.md) · [Run the finite checks](notes/square.md#5-reproduction)

**Lean 4 proves the bound for every length.** The [theorem with the sum written out](formal/Erdos176/Goss/Universal.lean) takes an arbitrary function on the natural numbers and assumes only that its first $k^2$ values are signs. By [counting errors in odd columns](notes/sectors.md) the proof covers every $k\ge148$ ([Lean](formal/Erdos176/Sectors/Bound.lean)) with the standard mathlib axioms. The [62 remaining matrix checks](formal/Erdos176/Goss/FiniteSquare.lean) use `native_decide` and hence trust the Lean compiler. Lean builds each matrix from the length alone. The sharper results for individual primes have separate certificates.

Lean also proves [the exact threshold at every Mersenne length](formal/Erdos176/Goss/Mersenne.lean). From $m=8$ onward the [proof of equality](formal/Erdos176/Cycle/Bound.lean) requires only the standard mathlib axioms.

**The two exponential questions.** The [short Lean proof](formal/Erdos176/Exponential.lean) gives $N(k,2)\le3^k$ for $k\ge2$ and $N(k,\sqrt{k})\le3^k$ for $k\ge1$. Both [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/176.lean) ask for an integer base. In both cases 3 is the smallest possible because the eight signs $++--++--$ defeat base 2 at $k=3$. The [check file](formal/CheckExponential.lean) expands both statements and allows only the standard mathlib axioms. This short proof uses the [weighted second moment](formal/Erdos176/Bound.lean) and can be built separately from the sharp square bound.

**An earlier formal bound for every length.** Combining the [stability argument](notes/stability.md) with the [pair count](notes/four.md) gives, for every $k\ge2$,

```math
\boxed{N(k,2)\le k^2+\min\{\lfloor k/2\rfloor,\lfloor5\sqrt k\rfloor\}.}
```

**An arithmetic criterion.** We also prove $N(k,2)\le k^2$ whenever $k+1$ has an odd divisor $r>1$ with $100r^2\le k$. The [proof](notes/stability.md#6-an-odd-divisor-removes-the-error-term) uses the fact that any avoiding string on $k^2$ positions must be close to a string of period $k+1$.

The [interlaced columns argument](notes/odd.md) gives seven earlier cutoffs. For instance, if $3\mid k+1$ it suffices to have $k\ge292$. [Lean checks the seven families](formal/Erdos176/Odd/Special.lean) by kernel reduction. The [new estimates](formal/Erdos176/Charges/Bound.lean) give the bound from $95,129,153$ if $k+1$ is divisible by $3,5,7$, respectively.

The leading coefficient is sharp. [Lean proves both limits](formal/Erdos176/Goss/Asymptotics.lean) with the three standard axioms. We have $\limsup_{k\to\infty}N(k,2)/k^2=1$ and the ratio tends to one along the primes.

**The linear term along the primes.** For a set of primes of relative density one we obtain $N(p,2)=p^2-p+O(p^{99/100})$. The [argument](notes/second-order.md) uses columns modulo $k$ and $k+1$. The [finite theorem in Lean](formal/Erdos176/Linear/Bound.lean) gives $N(k,2)\le k(k-1)+\lceil k/H\rceil$ for $H\ge10000$, odd $k\ge H^{100}$ and an odd divisor $3\le r\le H$ of $k+1$. The [elementary counting argument](notes/sieve.md) gives at most $O(X/(\log X)^2)$ exceptions up to $X$. [Lean checks the relative density statement](formal/Erdos176/Sieve/Primes.lean). The constant term is still open.

**31 is the first counterexample to the proposed prime formula.** The [formula in the Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/176#post-8414) predicts 932. We obtain **$N(31,2)=961$** and give a [standalone Lean proof of the counterexample](pruebas/Contraejemplo31.lean).

Here $N(k,ℓ)$ denotes the least $n$ such that every string of $n$ signs contains $k$ equally spaced positions, with positive spacing, whose sum has absolute value at least $ℓ$. The [original problem](https://www.erdosproblems.com/176) asks for good upper bounds. The prime formula is a later question about exact values.

## A counterexample you can check by hand

Repeat a block of sixteen plus signs and sixteen minus signs thirty times. A 31-term progression in these 960 positions has step at most 31. Append one more term in the infinite repetition. In 32 terms each visited residue modulo 32 occurs just as often as its partner 16 positions away, since the greatest common divisor of the step and 32 divides 16. The sum is zero. Removing the extra term leaves a sum of $1$ or $-1$.

The [construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Stripes.lean) and [general lower bound](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) appeared in [*Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy*, v1.0.0](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0) on 12 December 2026. We [apply the bound](RESULTS.md#the-counterexample) to the proposed prime formula. It gives $N(k,2)\ge k^2$ whenever $k=2^m-1$ with $m\ge2$. The [formal classification](formal/Erdos176/Period/Finite.lean) identifies exactly when a counterexample of period at most $2k$ can occur at length $k(k-1)+2$ for odd $k\ge7$.

## Exact results and certificates

| $k$ | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Proposed value | 112 | 158 | 274 | 344 | 508 | 814 | 932 |
| Certified $N(k,2)$ | 112 | 158 | 274 | 344 | 508 | 814 | **961** |

The [certificate index](RESULTS.md#exact-thresholds) links each result to its data, proof and prior work. The first three entries were previously recorded. The [minimality theorem](formal/Erdos176/Initial.lean) combines the six earlier values with the counterexample.

## Goss's conjecture

For even $k$, [periodicity](formal/Erdos176/Goss/Reduction.lean) gives an immediate contradiction. For odd $k$, an avoiding string would have sum $1$ or $-1$ on every progression. We use this restriction to get incompatible estimates for a sum of squares. The proof in the paper treats the eight closest cases by [counting how many signs of each kind are in every column](notes/profile.md).

The paper uses [integer matrices](notes/goss.md) at 101 lengths and [integer comparisons](pruebas/square.py) at the other 868 odd lengths below 1940. An [alternative proof](notes/square.md#6-an-alternative-with-109-matrices) replaces the eight closest comparisons with additional matrices.

The [Lean proof](notes/universal.md) follows a shorter route through the finite cases. It uses [a finite average](notes/projection.md), [two interlaced diagonals](notes/interlace.md), [four shifts](notes/quartets.md), [a sharper count of steps](notes/restore.md) and [two truncations](notes/truncation.md). The [endpoint estimate](notes/coupling.md) and [two distinguished columns](notes/bias.md) reduce the interval above 157 to seven lengths. Comparing [error counts across adjacent strips](notes/layers.md) handles all seven with kernel reduction. [Summing endpoints by residue class](notes/charges.md) removes thirteen more matrix computations below 158. [Counting odd columns separately](notes/sectors.md) replaces the matrix at 151. The [executable matrix test](notes/goss.md#running-the-proof-in-lean) proves both reflection blocks in Lean. Separate computations give [the exact value 3969 at 63](formal/Erdos176/Goss/SixtyThree.lean) and [16129 at 127](formal/Erdos176/Goss/OneTwentySeven.lean).

## Earlier bounds

The [block proof](notes/linear.md) counts the same correlation by blocks of $k^2$ positions and by the possible slots of each progression. It proves $k^2+3k$ for every odd $k\ge101$. The remaining lengths follow from the finite checks and the even case above. The [indexing tests](pruebas/linear.py) are independent of the finite certificates.

The [quartic weight argument](notes/quartic.md) gives, for every $k\ge3$,

```math
N(k,2)\le\left\lceil\frac{9(k^2-1)}5\right\rceil-1.
```

The proof groups all pairs of slots with the same separation. This lets us put more weight on progressions with large steps and improves the leading coefficient from $39/20$ to $9/5$. [Lean checks the full argument](formal/Erdos176/Quartic/Bound.lean) with the standard mathlib axioms. The [short Python check](pruebas/quartic.py) verifies the polynomial inequalities independently.

## Check the results

The following commands run from the root of the repository. The Python example needs Python 3.10 or later. Each C++ checker is self-contained and works with GCC or Clang.

~~~sh
python3 pruebas/mersenne.py
python3 pruebas/stability.py
python3 pruebas/large.py
python3 pruebas/grid.py
python3 pruebas/cap.py
python3 pruebas/center.py
python3 pruebas/interior.py
python3 pruebas/odd.py
python3 pruebas/square.py
python3 pruebas/square_audit.py
python3 pruebas/interlace.py
python3 pruebas/quartets.py
python3 pruebas/restore.py
python3 pruebas/truncation.py
python3 pruebas/profile_audit.py
python3 pruebas/linear.py
python3 pruebas/quartic.py
mkdir -p tmp
g++ -O2 -std=c++17 pruebas/primos.cpp -o tmp/check-primes
tmp/check-primes
g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/check-goss
python3 pruebas/square.py --matrix tmp/check-goss
~~~

For the counterexample alone, use Lean 4.28.0 without mathlib or the certificate files.

~~~sh
lean pruebas/Contraejemplo31.lean
~~~

For the development and the [universal theorem](notes/universal.md), use the [pinned dependencies](formal/lake-manifest.json). The `Erdos176.Goss.Universal` target includes the larger finite computations. Allow several hours on a laptop for a clean build.

~~~sh
cd formal
lake exe cache get
export LEAN_NUM_THREADS=1
lake build Erdos176.Exponential
lake lean CheckExponential.lean
lake build
lake build Erdos176.Goss.Universal Erdos176.Goss.Mersenne Erdos176.Goss.Asymptotics
lake lean CheckUniversal.lean
lake build Erdos176.Linear.Bound
lake lean CheckLinear.lean
lake build Erdos176.Sieve.Primes
lake lean CheckDensity.lean
~~~

The [verification notes](RESULTS.md#reproduce-the-checks) describe the checks in Python and the trust assumptions. The counterexample does not depend on native computation. The exact prime values use Lean's native compiler for the finite arithmetic.

## Scope and credits

The original questions have been studied by [Kenta Kitamura for discrepancy two](https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean), [Kitamura for the square-root threshold](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean) and [Cinna Davis's collection for proportional discrepancy](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/). That page now marks its stated result as formalized in Lean. It reports no independent mathematical review of the written proof. The [weighted second moment of 73is37backwards](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md) is a direct antecedent of our [general bounds](formal/Erdos176.lean).

[AItoBit](https://github.com/AItoBit/erdos176-palomar) formalized cubic bounds for discrepancy two and for a fixed fraction of the square-root threshold. [*Quadratic Bounds*](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0) proved $N(k,2)\le18k^2$ in Lean and showed that the leading coefficient cannot be less than one.

This research was developed under the direction of Alejandro Perez-Valseca. OpenAI Codex developed the mathematical arguments, computations, formalizations and drafts. The [Spanish research notes](README.es.md) contain the original derivations and search records.
