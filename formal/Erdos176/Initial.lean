import Erdos176.PrimeLower
import Erdos176.SmallPrimes
import Erdos176.Nineteen
import Erdos176.TwentyThree
import Erdos176.Upper29
import Erdos176.ThirtyOne
import Mathlib.Order.Bounds.Defs

/-! The exact prediction at p, and how to prove minimality in the proposed range. -/
namespace Erdos176

def Prediction (p : ℕ) := ∀ n : ℕ, ForcesTwo n p ↔ p*(p-1)+2 ≤ n

theorem prediction_of_upper (p : ℕ) (hp : Nat.Prime p) (hk : 3 ≤ p)
    (hu : ForcesTwo (p*(p-1)+2) p) : Prediction p := by
  intro n
  constructor
  · intro hn
    exact le_of_not_gt fun h => prime_lower p n hp hk h hn
  · intro h f hf
    obtain ⟨a,d,ha,hd,he,hv⟩ := hu f (fun i h1 h2 => hf i h1 (le_trans h2 h))
    exact ⟨a,d,ha,hd,le_trans he h,hv⟩

theorem failure31 : ¬ Prediction 31 := by
  intro h
  exact lower31 932 (by decide) ((h 932).mpr (by decide))

def failingPrimes : Set ℕ := {p | Nat.Prime p ∧ 11 ≤ p ∧ ¬ Prediction p}

theorem exact29 (n : ℕ) : ForcesTwo n 29 ↔ 814 ≤ n :=
  prediction_of_upper 29 (by decide) (by decide) upper29 n

/-- Among the primes p ≥ 11, 31 is the first exception to N(p,2)=p(p−1)+2. -/
theorem first_counterexample : IsLeast failingPrimes 31 := by
  refine ⟨⟨by decide,by decide,failure31⟩,?_⟩
  intro p h
  obtain ⟨hp,hl,hf⟩ := h
  by_contra hb
  have hh : ∀ q : Fin 31, 11 ≤ q.val → Nat.Prime q.val →
      q.val=11 ∨ q.val=13 ∨ q.val=17 ∨ q.val=19 ∨ q.val=23 ∨ q.val=29 := by decide
  have he : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 :=
    hh ⟨p,by omega⟩ hl hp
  apply hf
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact11
  · exact exact13
  · exact exact17
  · exact exact19
  · exact exact23
  · exact exact29

end Erdos176
#print axioms Erdos176.failure31
#print axioms Erdos176.exact29
#print axioms Erdos176.first_counterexample
