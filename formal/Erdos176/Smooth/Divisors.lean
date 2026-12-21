import Erdos176.Smooth.Settings
import Erdos176.Mirror.Rates

/-! A few more short divisors. Each finite test is reduced in the kernel. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

set_option maxRecDepth 8192

def price (k r j : ℕ) := ((k:ℤ)+1)*Odd.stripPrice k r j

lemma divisor_test {t C : ℕ} (safe : Safe (k^2) k f) (hk : 3 ≤ k)
    (hr : 2 ≤ r) (ho : r%2=1) (hd : r ∣ k+1)
    (ht : valid k M t C r (price k r)) : False := by
  exact apply_valid safe hk ht
    (fun _ hj => Odd.strip_odd safe hr ho hd (by omega) (by omega))

lemma test5 : ∀ i ∈ range 8,
    valid (179+5*i) 10 30 2500 5 (price (179+5*i) 5) := by decide +kernel

lemma divisor5 (safe : Safe (k^2) k f) (hk : 176 ≤ k) (hd : 5 ∣ k+1) : False := by
  by_cases hu : 215 ≤ k
  · exact Mirror.divisor5 safe hu hd
  have ht := test5 ((k-179)/5) (mem_range.mpr (by omega))
  rw [show 179+5*((k-179)/5)=k by omega] at ht
  exact divisor_test safe (by omega) (by decide : 2 ≤ 5) (by decide) hd ht

lemma test7 : ∀ i ∈ range 11,
    valid (209+7*i) 10 33 2800 7 (price (209+7*i) 7) := by decide +kernel

lemma divisor7 (safe : Safe (k^2) k f) (hk : 208 ≤ k) (hd : 7 ∣ k+1) : False := by
  by_cases hu : 281 ≤ k
  · exact Mirror.divisor7 safe hu hd
  have ht := test7 ((k-209)/7) (mem_range.mpr (by omega))
  rw [show 209+7*((k-209)/7)=k by omega] at ht
  exact divisor_test safe (by omega) (by decide : 2 ≤ 7) (by decide) hd ht

lemma test11 : ∀ i ∈ range 13,
    valid (285+11*i) 11 33 3100 11 (price (285+11*i) 11) := by decide +kernel

lemma divisor11 (safe : Safe (k^2) k f) (hk : 276 ≤ k) (hd : 11 ∣ k+1) : False := by
  by_cases hu : 420 ≤ k
  · exact Mirror.divisor11 safe hu hd
  have ht := test11 ((k-285)/11) (mem_range.mpr (by omega))
  rw [show 285+11*((k-285)/11)=k by omega] at ht
  exact divisor_test safe (by omega) (by decide : 2 ≤ 11) (by decide) hd ht

def short (k : ℕ) : Prop :=
  (149 ≤ k ∧ 3 ∣ k+1) ∨ (176 ≤ k ∧ 5 ∣ k+1) ∨
  (208 ≤ k ∧ 7 ∣ k+1) ∨ (276 ≤ k ∧ 11 ∣ k+1)

theorem by_short (safe : Safe (k^2) k f) (hd : short k) : False := by
  rcases hd with h3|h5|h7|h11
  · exact Mirror.divisor3 safe h3.1 h3.2
  · exact divisor5 safe h5.1 h5.2
  · exact divisor7 safe h7.1 h7.2
  · exact divisor11 safe h11.1 h11.2

#print axioms by_short

end Erdos176.Smooth
