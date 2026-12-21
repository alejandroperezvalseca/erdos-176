import Erdos176.Goss.Universal
import Erdos176.Goss.Mersenne
import Erdos176.Goss.Asymptotics
import Lean.Util.CollectAxioms

/-!
Run with "lake lean CheckUniversal.lean" after building all three modules.
This checks the statement in elementary notation and rejects unexpected
axioms, including an admitted proof in any transitive dependency.
-/

open Finset

-- No assumptions on f outside 1,...,k².
example (k : ℕ) (hk : k ≥ 2) (f : ℕ → ℤ)
    (hf : ∀ i, 1 ≤ i → i ≤ k*k → f i = -1 ∨ f i = 1) :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a+(k-1)*d ≤ k*k ∧
      2 ≤ |∑ i ∈ range k, f (a+i*d)| := by
  rw [← sq]
  apply Erdos176.threshold_two_square k hk
  intro i hi hu
  rw [sq] at hu
  rcases hf i hi hu with e|e <;> rw [e] <;> decide

open Lean in
run_cmd do
  let imports := (← getEnv).allImportedModuleNames
  for mod in [`Erdos176.Initial, `Erdos176.SmallPrimes, `Erdos176.Nineteen,
      `Erdos176.TwentyThree, `Erdos176.Upper29, `Erdos176.Upper31] do
    if imports.contains mod then
      throwError "Unexpected prime certificate dependency {mod}"
  logInfo "No prime certificate modules imported"
  for mod in [`Erdos176.Goss.Through95, `Erdos176.Goss.Cases.K125,
      `Erdos176.Goss.Cases.K129, `Erdos176.Goss.Cases.K131,
      `Erdos176.Goss.Cases.K137, `Erdos176.Goss.Cases.K139,
      `Erdos176.Goss.Cases.K143, `Erdos176.Goss.Cases.K151,
      `Erdos176.Goss.Cases.K153,
      `Erdos176.Goss.Cases.K157] do
    if imports.contains mod then
      throwError "Redundant matrix dependency {mod}"
  logInfo "No superseded matrix modules imported"
  let base : List Name := [`propext, `Classical.choice, `Quot.sound]
  let computed := base ++ [`Lean.ofReduceBool, `Lean.trustCompiler]
  let check := fun (name : Name) (allowed : List Name) => do
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
  for name in [``Erdos176.goss_large, ``Erdos176.goss_from_158,
      ``Erdos176.goss_from_152, ``Erdos176.goss_from_148,
      ``Erdos176.Sectors.square151, ``Erdos176.goss_outside_five, ``Erdos176.goss_by_divisibility,
      ``Erdos176.goss_outside_six, ``Erdos176.limsup_ratioTwo,
      ``Erdos176.prime_filter_neBot, ``Erdos176.tendsto_ratioTwo_primes,
      ``Erdos176.Goss.Input.sound, ``Erdos176.exact_mersenne_large] do
    check name base
  for name in [``Erdos176.goss, ``Erdos176.threshold_two_square,
      ``Erdos176.exact_mersenne, ``Erdos176.N₂_square, ``Erdos176.N₂_mersenne,
      ``Erdos176.forcesTwo_iff, ``Erdos176.N₂_prime_bounds] do
    check name computed
