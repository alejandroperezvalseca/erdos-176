import Erdos176.Sieve.Power
import Erdos176.Linear.Bound

/-! The second term at a set of primes of relative density one. -/
namespace Erdos176

open Finset
set_option maxHeartbeats 850000

/-- On the covered set the error is at most 4 times the 99/100 power of p.
All quantities in this version of the inequality are natural numbers. -/
theorem N₂_covered (p : ℕ) (hp : Nat.Prime p) (h : Sieve.covered p) :
    p*(p-1)+2 ≤ N₂ p ∧ (N₂ p-p*(p-1))^100 ≤ 4^100*p^99 := by
  obtain ⟨H,hH,hl,hu,r,hr,ho,hd,hrH⟩ := Sieve.optimise h
  obtain ⟨ha,hb⟩ := N₂_prime_linear p H r hp hH hl hr ho hd hrH
  exact ⟨ha,Sieve.power_estimate hH hl hu (by omega)⟩

/-- For every M, at most a fraction 1/M of the primes up to N can fail the
second-term estimate, for every sufficiently large N. -/
theorem N₂_prime_density (M : ℕ) :
    ∃ B, ∀ N≥B,
      M*((Sieve.pool N).filter (fun p =>
        ¬(p*(p-1)+2 ≤ N₂ p ∧ (N₂ p-p*(p-1))^100 ≤ 4^100*p^99))).card ≤
        (Sieve.pool N).card := by
  obtain ⟨B,hB⟩ := Sieve.density_one M
  refine ⟨B,fun N hN => ?_⟩
  refine le_trans (Nat.mul_le_mul_left M (card_le_card ?_)) (hB N hN)
  intro p hp
  obtain ⟨hx,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hx,fun h => hh (N₂_covered p (mem_filter.mp hx).2 h)⟩

end Erdos176
