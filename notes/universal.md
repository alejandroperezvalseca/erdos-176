# Rebuilding the universal theorem in Lean

Alejandro Perez-Valseca · 21 December 2026 · [Theorem](../formal/Erdos176/Goss/Universal.lean) · [Statement and axiom check](../formal/CheckUniversal.lean) · [Paper](../output/pdf/goss-square-bound.pdf)

The main declaration is `Erdos176.goss`. The equivalent `Erdos176.threshold_two_square` spells out the finite interval and the sum.

~~~lean
theorem threshold_two_square (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k^2 ∧
        2 ≤ |∑ i ∈ Finset.range k, f (a+i*d)|
~~~

This quantifies over all $k\ge2$ and all assignments of signs on $1,\ldots,k^2$. Both the starting index and the common difference are positive. The endpoint bound puts the whole progression in the interval. The [check file](../formal/CheckUniversal.lean) uses $f(i)=-1$ or $f(i)=1$ directly and replaces the square by $k\cdot k$.

## 1. Reproduction

From a clean checkout, use the [pinned Lean toolchain](../formal/lean-toolchain) and [mathlib revision](../formal/lake-manifest.json). The full proof is a separate build target. The following commands build it, the sharpness theorem, both limits and the check file.

~~~sh
cd formal
lake exe cache get
export LEAN_NUM_THREADS=1
lake build Erdos176.Goss.Universal Erdos176.Goss.Mersenne Erdos176.Goss.Asymptotics
lake lean CheckUniversal.lean
~~~

Allow several hours for a first build on a laptop. The thread limit keeps large matrix calculations from running concurrently. Lake saves the compiled modules, including individual large instances, so a subsequent build reuses completed work. The ordinary `lake build` target is smaller. To reproduce just the analytic reduction from 148 onward, run `lake build Erdos176.Sectors.Bound` from the same directory.

**Reproduction of the paper.** On 21 December 2026 we rebuilt [the revision cited in version 2 of the paper](https://github.com/alejandroperezvalseca/erdos-176/tree/3f7d05e0a8cebb1da8b4e8d819ead3bb978cf8f4/formal) with Lean 4.28.0 on Linux x86-64, using one Lean thread. We extracted only `formal/` with `git archive`, reused the pinned external packages and started with no `.lake/build` directory or `resultados/` files. The universal and Mersenne targets took 127 minutes together. The two limits took another 42 seconds. With the axiom check the full run took about 133 minutes. All 17 checks in [that revision](https://github.com/alejandroperezvalseca/erdos-176/blob/3f7d05e0a8cebb1da8b4e8d819ead3bb978cf8f4/formal/CheckUniversal.lean) passed. The [subsequent proof at 151](sectors.md) lowers the start of the analytic range from 152 to 148. It adds three entries to the axiom check.

The [verification record](../resultados/lean-2026-12-21.txt) lists the versions, commands and axiom sets for both runs. The [combined build](https://github.com/alejandroperezvalseca/erdos-176/tree/6f03820c38f9cfa986c706f99994da1c7ed1aa52/formal) reused compiled modules. It passed the 20 checks below, the [nine checks of the finite estimate](../formal/CheckLinear.lean) and the [ten checks of the prime count and its consequence](../formal/CheckDensity.lean). The 17 declarations common to the two runs have identical sets of axioms.

## 2. Exhaustion of lengths

| Lengths | Proof |
|---|---|
| Even, $k\ge2$ | [Consecutive windows and a progression of step $k$](../formal/Erdos176/Goss/Reduction.lean) |
| $2\le k\le147$ | [Finite theorem](../formal/Erdos176/Goss/FiniteSquare.lean), using [divisors 3 and 5](charges.md) when applicable |
| $149,151$ | [Divisor 3 and the odd columns at period 152](sectors.md) |
| $153,155,157$ | [The endpoint sum and odd divisors](../formal/Erdos176/Charges/Bound.lean) |
| $158\le k\le187$ outside the list below | [A finite covering argument](../formal/Erdos176/Bias/Reduction.lean) using divisors and the estimates at 159 and 181 |
| $163,165,171,175,177,183,187$ | [Error counts across strips](layers.md) and [seven comparisons evaluated by the kernel](../formal/Erdos176/Layers/Seven.lean) |
| $k\ge188$ | [Two distinguished columns](bias.md) and [large-length theorem](../formal/Erdos176/Cycle/Bound.lean) |

The [paper](square.md) uses a different partition. The Lean proof does not read the recorded pivot minima, the Python comparisons or the C++ output. The [initial cases](../formal/Erdos176/Goss/Initial.lean) reconstruct both factors at all fifteen odd lengths through 31. The [remaining matrix calculations](goss.md#running-the-proof-in-lean) also start from the lengths alone. The certificates for individual prime thresholds belong to [a separate target](../formal/Erdos176/Initial.lean). From 148 onward the [analytic theorem](../formal/Erdos176/Sectors/Bound.lean) uses inequalities and kernel reduction. This includes all 1,724 lengths in the original list.

The [independent calculation](../pruebas/square_audit.py) reconstructs the list left open [after the test through 157](https://github.com/alejandroperezvalseca/erdos-176/tree/e764b8363ed2c4ba2fbcee6a77dea650e49d88b3). Its smallest length is 159 and its largest is 5761. The paper covers 23 of those lengths by matrices, 687 by the short comparison, 8 by [column scores](profile.md) and 1,006 by the argument for $k\ge1940$. In Lean the single theorem `goss_from_148` covers the whole list.

The 62 matrix lengths are all 39 odd integers from 3 through 79, [these 15 lengths](../formal/Erdos176/Goss/Selected.lean) between 80 and 120, and $121,123,127,133,135,141,145,147$. The [finite proof](../formal/Erdos176/Goss/FiniteSquare.lean) checks that the cases are exhaustive. The longer optional matrix batches in the repository supply alternative proofs.

## 3. Trust assumptions

The [check file](../formal/CheckUniversal.lean) first rejects imports of the prime certificate modules and of superseded matrix batches. It then inspects the transitive dependencies of each declaration using `Lean.collectAxioms`. It fails on an unexpected axiom, including `sorryAx`. The two sets below match the results printed by Lean.

| Declaration | Axioms |
|---|---|
| `Erdos176.goss_large`, `Erdos176.goss_from_158`, `Erdos176.goss_from_152`, `Erdos176.goss_by_divisibility`, `Erdos176.goss_outside_six`, `Erdos176.Goss.Input.sound`, `Erdos176.exact_mersenne_large` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos176.goss_from_148`, `Erdos176.goss_outside_five`, `Erdos176.Sectors.square151` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos176.limsup_ratioTwo`, `Erdos176.prime_filter_neBot`, `Erdos176.tendsto_ratioTwo_primes` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos176.goss`, `Erdos176.threshold_two_square`, `Erdos176.exact_mersenne`, `Erdos176.forcesTwo_iff`, `Erdos176.N₂_square`, `Erdos176.N₂_mersenne`, `Erdos176.N₂_prime_bounds` | The same three plus `Lean.ofReduceBool` and `Lean.trustCompiler` |

The extra axioms arise from `native_decide` in the finite part. The [general arithmetic argument](../formal/Erdos176/Goss/BatchProof.lean) proves that a successful computation suffices. The compiler is trusted to evaluate the concrete Boolean tests. The analytic part uses ordinary kernel reduction for its finite comparisons.

## 4. Sharpness

The [Mersenne theorem](../formal/Erdos176/Goss/Mersenne.lean) states for all $m\ge2$ and all $n$ that `ForcesTwo n (2^m-1)` holds exactly when $(2^m-1)^2\le n$. The lower bound follows from the [earlier stripe construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean). The equality holds for all exponents in this range, including those for which $2^m-1$ is composite.

## 5. The leading constant

The [threshold definition](../formal/Erdos176/Goss/Threshold.lean) sets `N₂ k` equal to the infimum in the natural numbers of the forcing lengths. For $k\ge2$ that set contains $k^2$ by the universal theorem. The declaration `forcesTwo_iff` proves that a length $n$ forces discrepancy two if and only if $N(k,2)\le n$. Thus [`N₂_square`](../formal/Erdos176/Goss/Universal.lean) and [`N₂_mersenne`](../formal/Erdos176/Goss/Mersenne.lean) express the main results directly in terms of the least length.

The [two limits](../formal/Erdos176/Goss/Asymptotics.lean) only use the upper bound for $k\ge188$ and the equality for $m\ge8$. Both proofs use the three standard axioms.

```math
\limsup_{k\to\infty}\frac{N(k,2)}{k^2}=1,\qquad
\lim_{\substack{p\to\infty\\ p\ \mathrm{prime}}}\frac{N(p,2)}{p^2}=1 .
```

For the first statement the ratio is eventually at most one, with equality at arbitrarily large lengths $2^m-1$. For the second, the [prime lower bound](../formal/Erdos176/PrimeLower.lean) gives

```math
1-\frac1p+\frac{2}{p^2}\le\frac{N(p,2)}{p^2}\le1
\qquad (p\text{ an odd prime}).
```

The declaration `prime_filter_neBot` checks that there are arbitrarily large primes. The prime limit makes no assumption on how many Mersenne primes exist.

## 6. The linear term for primes

The [finite estimate](second-order.md) and an [elementary count of exceptions](sieve.md) give the more precise relation $N(p,2)=p^2-p+O(p^{99/100})$ on a set of primes of relative density one. The [formal statement](../formal/Erdos176/Sieve/Primes.lean) has a direct counting interpretation. For every integer $M>0$, once $X$ is large enough, at most a fraction $1/M$ of all primes up to $X$ can fail the bounds

```math
2\le N(p,2)-p(p-1)\le 4p^{99/100}.
```

Run the following in `formal/` to build both parts and check all 19 declarations against the three standard axioms.

~~~sh
lake build Erdos176.Linear.Bound Erdos176.Sieve.Primes
lake lean CheckLinear.lean
lake lean CheckDensity.lean
~~~
