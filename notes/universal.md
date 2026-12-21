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

From a clean checkout, use the [pinned Lean toolchain](../formal/lean-toolchain) and [mathlib revision](../formal/lake-manifest.json). The full proof is a separate build target. The following commands build it, the sharpness theorem, and the check file.

~~~sh
cd formal
lake exe cache get
export LEAN_NUM_THREADS=1
lake build Erdos176.Goss.Universal Erdos176.Goss.Mersenne
lake lean CheckUniversal.lean
~~~

Allow several hours for a first build on a laptop. The thread limit keeps large matrix calculations from running concurrently. Lake saves the compiled modules, including individual large instances, so a subsequent build reuses completed work. The ordinary `lake build` target is smaller. To reproduce just the analytic reduction, run `lake build Erdos176.Layers.Bound` from the same directory.

## 2. Exhaustion of lengths

| Lengths | Proof |
|---|---|
| Even, $k\ge2$ | [Consecutive windows and a progression of step $k$](../formal/Erdos176/Goss/Reduction.lean) |
| $2\le k\le157$ | [Finite theorem](../formal/Erdos176/Goss/Through157.lean), using the odd-divisor bound when applicable |
| $158\le k\le187$ outside the list below | [A finite covering argument](../formal/Erdos176/Bias/Reduction.lean) using divisors and the estimates at 159 and 181 |
| $163,165,171,175,177,183,187$ | [Error counts across strips](layers.md) and [seven comparisons evaluated by the kernel](../formal/Erdos176/Layers/Seven.lean) |
| $k\ge188$ | [Two distinguished columns](bias.md) and [large-length theorem](../formal/Erdos176/Cycle/Bound.lean) |

The [paper](square.md) uses a different partition. The Lean proof does not read the recorded pivot minima, the Python comparisons or the C++ output. The [initial cases](../formal/Erdos176/Goss/Initial.lean) reconstruct both factors at all fifteen odd lengths through 31. The [remaining matrix calculations](goss.md#running-the-proof-in-lean) also start from the lengths alone. The certificates for individual prime thresholds belong to [a separate target](../formal/Erdos176/Initial.lean). From 158 onward the [analytic theorem](../formal/Erdos176/Layers/Bound.lean) uses inequalities and kernel reduction. This includes all 1,724 lengths in the original list.

## 3. Trust assumptions

The [check file](../formal/CheckUniversal.lean) first rejects imports of the prime certificate modules. It then inspects the transitive dependencies of each declaration using `Lean.collectAxioms`. It fails on an unexpected axiom, including `sorryAx`. The two sets below match the results printed by Lean.

| Declaration | Axioms |
|---|---|
| `Erdos176.goss_large`, `Erdos176.goss_from_158`, `Erdos176.Goss.Input.sound`, `Erdos176.exact_mersenne_large` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos176.goss`, `Erdos176.threshold_two_square`, `Erdos176.exact_mersenne` | The same three plus `Lean.ofReduceBool` and `Lean.trustCompiler` |

The extra axioms arise from `native_decide` in the finite part. The [general arithmetic argument](../formal/Erdos176/Goss/BatchProof.lean) proves that a successful computation suffices. The compiler is trusted to evaluate the concrete Boolean tests. The analytic part uses ordinary kernel reduction for its finite comparisons.

## 4. Sharpness

The [Mersenne theorem](../formal/Erdos176/Goss/Mersenne.lean) states for all $m\ge2$ and all $n$ that `ForcesTwo n (2^m-1)` holds exactly when $(2^m-1)^2\le n$. The lower bound follows from the [earlier stripe construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean). The equality holds for all exponents in this range, including those for which $2^m-1$ is composite.
