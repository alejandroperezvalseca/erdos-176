import Erdos176.Odd.Cutoff
import Erdos176.Stability.Bound

/-! Seven explicit subfamilies, using only kernel reduction for the numerical comparisons. -/
namespace Erdos176.Odd
open Finset Stability Center
open Four (Safe)
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

def criterion (k : ℕ) : Prop :=
  (292 ≤ k ∧ 3 ∣ k+1) ∨
  (436 ≤ k ∧ 5 ∣ k+1) ∨
  (591 ≤ k ∧ 7 ∣ k+1) ∨
  (941 ≤ k ∧ 11 ∣ k+1) ∨
  (1132 ≤ k ∧ 13 ∣ k+1) ∨
  (1542 ≤ k ∧ 17 ∣ k+1) ∨
  (1760 ≤ k ∧ 19 ∣ k+1)

theorem impossible (safe : Safe (k^2) k f) (h : criterion k) : False := by
  rcases h with h|h|h|h|h|h|h
  · exact cutoff safe (by decide : 2 ≤ 3) (by decide) h.2 h.1 (by decide) 14 23 7
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 5) (by decide) h.2 h.1 (by decide) 13 32 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 7) (by decide) h.2 h.1 (by decide) 12 36 11
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 11) (by decide) h.2 h.1 (by decide) 11 39 13
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 13) (by decide) h.2 h.1 (by decide) 11 40 15
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 17) (by decide) h.2 h.1 (by decide) 11 42 17
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cutoff safe (by decide : 2 ≤ 19) (by decide) h.2 h.1 (by decide) 11 44 18
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem sufficient (k : ℕ) (h : criterion k) : ForcesTwo (k^2) k :=
  from_impossible (fun _ safe => impossible safe h)

end Erdos176.Odd
