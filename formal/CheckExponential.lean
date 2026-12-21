import Erdos176.Exponential
import Lean.Util.CollectAxioms

/-!
Run "lake lean CheckExponential.lean" after "lake build Erdos176.Exponential".
State both targets directly in terms of an arbitrary finite signing.
The two tests of minimality include the lower bound at k = 3.
-/

open Erdos176

example : ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ f : ℕ → ℤ, (∀ n, 1 ≤ n → n ≤ C ^ k → f n = 1 ∨ f n = -1) →
      ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ C ^ k ∧
        2 ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)| :=
  erdos_176_l_equals_2

example : ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ f : ℕ → ℤ, (∀ n, 1 ≤ n → n ≤ C ^ k → f n = 1 ∨ f n = -1) →
      ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ C ^ k ∧
        Real.sqrt k ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)| :=
  erdos_176_l_equals_sqrtk

open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for name in [``Erdos176.erdos_176_l_equals_2, ``Erdos176.erdos_176_l_equals_sqrtk,
      ``Erdos176.Exponential.least_two, ``Erdos176.Exponential.least_root] do
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
