import Erdos176.Sieve.Primes
import Lean.Util.CollectAxioms

/-!
Run "lake lean CheckDensity.lean" after "lake build Erdos176.Sieve.Primes".
Spell out the exact set being counted, including both endpoints of the interval.
-/

open Finset Erdos176

example (M : ℕ) :
    ∃ B, ∀ N≥B,
      M*((range (N+1)).filter (fun p =>
        Nat.Prime p ∧ ¬(p*(p-1)+2 ≤ N₂ p ∧ (N₂ p-p*(p-1))^100 ≤ 4^100*p^99))).card ≤
        ((range (N+1)).filter Nat.Prime).card := by
  simpa only [Sieve.pool, filter_filter] using N₂_prime_density M

open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for name in [``Erdos176.Sieve.off_zero, ``Erdos176.Sieve.diag_small,
      ``Erdos176.Sieve.upper, ``Erdos176.Sieve.ample, ``Erdos176.Sieve.prime_supply,
      ``Erdos176.Sieve.count_bound, ``Erdos176.Sieve.proportion_bound,
      ``Erdos176.Sieve.density_one, ``Erdos176.N₂_covered, ``Erdos176.N₂_prime_density] do
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
