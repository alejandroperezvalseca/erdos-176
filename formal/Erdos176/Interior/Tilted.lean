import Erdos176.Interior.Heavy
import Erdos176.Interior.Distance

/-! The two bounds obtained by flipping the odd-indexed signs give strip
inequalities with different slopes. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

def low (k h : ℕ) (f : ℕ → ℤ) :=
  2*((k:ℤ)+1)^2-18 ≤ 9*volume (maincol k f) (initial (model k h f))

def high (k h : ℕ) (f : ℕ → ℤ) :=
  3*((k:ℤ)+1)^2 ≤ 40*(distance k (model k h f) f+8*((k:ℤ)+1))

lemma tilted_cases (safe : Safe (k^2) k f) (hk : 259 ≤ k) (hp : k+1=2*h)
    (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    low k h f ∨ high k h f := by
  have hw := model_binary k h f
  have ha := model_anti hp f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  rcases le_total (2*imbalance (maincol k f)) ((k:ℤ)+1) with hl|hl
  · have hx := light hp hw ha hh hg (large_total safe (by omega)) hl
    exact Or.inl hx
  · exact Or.inr (heavy safe hk hp hw ha hh hc hl)

lemma strip_low (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (h1 : low k h f) (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-109-22*j)*k^2 ≤ 9*variance k j f := by
  have hx := total safe hk hp (show j+3 ≤ k by omega)
  have he := group_price safe (by omega) hp hj
  have hm : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold low at h1
  have hu := mul_le_mul_of_nonneg_left h1 hm
  have hv := mul_le_mul_of_nonneg_left hx hm
  have hl : 0 ≤ (72*(j:ℤ)^2+460*j+202)*k + 2*(4*j+3)*(9*j+58) := by positivity
  linarith only [hu,hv,he,hl]

lemma strip_high (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (h2 : high k h f) (hj : 4*(2*j+2) ≤ k+1) :
    (3*(k:ℤ)-323-92*j)*k^2 ≤ 20*variance k j f := by
  have hs := sum_le_sum (s:=range (k+1))
    (fun _ hb => strip_distance safe hk hp hj (mem_range.mp hb))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← distance_split] at hs
  push_cast at hs
  unfold high at h2
  have hu := mul_le_mul_of_nonneg_left h2 (show (0:ℤ) ≤ k-4*j-3 by omega)
  have hl : 0 ≤ (320*(j:ℤ)^2+1416*j+625)*k + (4*j+3)*(80*j+317) := by positivity
  unfold variance
  linarith only [hs,hu,hl]

end Erdos176.Interior
