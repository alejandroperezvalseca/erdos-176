import Erdos176.Goss.FiniteSquare
import Erdos176.Goss.Threshold
import Erdos176.PrimeLower

/-! Goss's square bound for discrepancy two at every length.
Only the 63 finite matrix instances below 152 use native evaluation. -/
namespace Erdos176

/-- For every length at least two, the first k² signs force discrepancy at least two. -/
theorem goss (k : ℕ) (hk : 2 ≤ k) : ForcesTwo (k^2) k := by
  by_cases hu : k ≤ 151
  · exact Goss.finite_square k hk hu
  exact goss_from_152 k (by omega)

/-- The same theorem with the interval, positive difference and sum written out. -/
theorem threshold_two_square (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ k^2 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k^2 ∧
        2 ≤ |∑ i ∈ Finset.range k, f (a+i*d)| :=
  goss k hk f hf

/-- The forcing condition is equivalent to reaching the least length. -/
theorem forcesTwo_iff (n k : ℕ) (hk : 2 ≤ k) : ForcesTwo n k ↔ N₂ k ≤ n :=
  ⟨N₂_le, Four.enlarge (N₂_forces_of (goss k hk))⟩

theorem N₂_square (k : ℕ) (hk : 2 ≤ k) : N₂ k ≤ k^2 :=
  N₂_le (goss k hk)

theorem N₂_prime_bounds (p : ℕ) (hp : Nat.Prime p) (hk : 3 ≤ p) :
    p*(p-1)+2 ≤ N₂ p ∧ N₂ p ≤ p^2 := by
  refine ⟨le_of_not_gt (fun h => prime_lower p _ hp hk h ?_), N₂_square p (by omega)⟩
  exact N₂_forces_of (goss p (by omega))

end Erdos176

#print axioms Erdos176.goss
#print axioms Erdos176.threshold_two_square
#print axioms Erdos176.N₂_square
#print axioms Erdos176.N₂_prime_bounds
