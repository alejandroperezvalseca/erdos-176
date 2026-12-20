import Erdos176.Grid.Angles
import Erdos176.Grid.Exceptions
import Erdos176.Cycle.Threshold

/-! An avoiding word must be far from every periodic word with opposite half-periods. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma initial_limit (safe : Safe (k^2) k f) (hk : 5 ≤ k) (w : ZMod (k+1) → ℤ) :
    initialCount k w f ≤ (∑ i ∈ range k, ∑ j ∈ range k, shortCost k w f i j)+7*(k:ℤ) :=
  sum_failures safe hk _ _ (fun i j => (cost_pos w f i j).1)
    (fun _ _ hj hi => fails_early safe hk hi hj)

lemma later_limit (safe : Safe (k^2) k f) (hk : 5 ≤ k) (w : ZMod (k+1) → ℤ) :
    laterCount k w f ≤ (∑ i ∈ range k, ∑ j ∈ range k, lateCost k w f i j)+7*(k:ℤ) :=
  sum_failures safe hk _ _ (fun i j => (cost_pos w f i j).2)
    (fun _ _ hj hi => fails_late safe hk hi hj)

lemma four_bound (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=0) :
    (k:ℤ)^2 ≤ 24*distance k w f + 158*k + 15 := by
  linarith only [even_need safe (by omega) hp hw ha hh,initial_limit safe hk w,
    tally_short safe hk hp hw ha]

lemma two_bound (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    (k:ℤ)^2 ≤ 20*distance k w f + 168*k + 25 := by
  linarith only [joint_need safe (by omega) hp hw ha,initial_limit safe hk w,
    later_limit safe hk w,tally_odd safe hk hp hw ha hh,tally_late safe hk hp hw ha hh hc]

lemma four_budget (safe : Safe (k^2) k f) (hk : 5 ≤ k) (ho : k%2=1) (hp : k+1=2*h)
    (hh : h%2=0) :
    ((k:ℤ)-1)*(k^2-158*k-15:ℤ) ≤ 24*(budget k f + 2*(k+1:ℤ)) := by
  have hu := four_bound safe hk hp (model_binary k h f) (model_anti hp f) hh
  have he := distance_loss safe (by omega) hp
  have hl := loss_total safe.sign (by omega) ho
  have hh' : 2*(h:ℤ) = k+1 := by omega
  linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℤ)≤k-1 by omega),he,hl,hh']

lemma two_budget (safe : Safe (k^2) k f) (hk : 900 ≤ k) (ho : k%2=1) (hp : k+1=2*h)
    (hh : h%2=1) :
    ((k:ℤ)-1)*(k^2-168*k-25:ℤ) ≤ 20*(budget k f + 2*(k+1:ℤ)) := by
  by_cases hd : 3 ∣ k+1
  · exact (divisor_impossible safe (by omega) ho 3 (by decide) (by decide) hd (by omega)).elim
  have hc : Nat.Coprime 3 (k+1) := Nat.prime_three.coprime_iff_not_dvd.mpr hd
  have hu := two_bound safe (by omega) hp (model_binary k h f) (model_anti hp f) hh hc
  have he := distance_loss safe (by omega) hp
  have hl := loss_total safe.sign (by omega) ho
  have hh' : 2*(h:ℤ) = k+1 := by omega
  linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℤ)≤k-1 by omega),he,hl,hh']

theorem no_four (safe : Safe (k^2) k f) (hk : 12349 ≤ k) (hm : k%4=3) : False := by
  have hl := four_budget safe (by omega) (by omega) (h:=(k+1)/2) (by omega) (by omega)
  have hu := stability safe (by omega) 48 (by decide) (by omega)
  push_cast at hu
  have hx : 12349 ≤ (k:ℤ) := by omega
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]

theorem no_two (safe : Safe (k^2) k f) (hk : 8657 ≤ k) (hm : k%4=1) : False := by
  have hl := two_budget safe (by omega) (by omega) (h:=(k+1)/2) (by omega) (by omega)
  have hu := stability safe (by omega) 40 (by decide) (by omega)
  push_cast at hu
  have hx : 8657 ≤ (k:ℤ) := by omega
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℤ))]


end Erdos176.Grid
