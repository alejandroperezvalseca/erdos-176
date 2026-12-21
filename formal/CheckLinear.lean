import Erdos176.Linear.Bound
import Lean.Util.CollectAxioms

/-!
Run "lake lean CheckLinear.lean" after "lake build Erdos176.Linear.Bound".
The statement below uses only a finite interval and the two possible signs.
-/

open Finset

example (k H r : ℕ) (hH : 10000≤H) (hl : H^100≤k) (hk : k%2=1)
    (hr : 3≤r) (ho : r%2=1) (hd : r ∣ k+1) (hrH : r≤H)
    (f : ℕ → ℤ) (hf : ∀ i, 1 ≤ i → i ≤ k*(k-1)+((k-1)/H+1) → f i = -1 ∨ f i = 1) :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a+(k-1)*d ≤ k*(k-1)+((k-1)/H+1) ∧
      2 ≤ |∑ i ∈ range k, f (a+i*d)| := by
  obtain ⟨hm,hx⟩ := Erdos176.Linear.ceil_cover k H (by omega) (by omega)
  apply Erdos176.linear_term k H r _ hH hl hk hr ho hd hrH hm hx
  intro i hi hu
  rcases hf i hi hu with e|e <;> rw [e] <;> decide

open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for name in [``Erdos176.Linear.energy_bound, ``Erdos176.Linear.predict_errors,
      ``Erdos176.Linear.obtain_model, ``Erdos176.Linear.Model.many,
      ``Erdos176.Linear.Model.periods, ``Erdos176.Linear.Model.impossible,
      ``Erdos176.linear_term, ``Erdos176.N₂_linear, ``Erdos176.N₂_prime_linear] do
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
