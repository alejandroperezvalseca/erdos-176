import Erdos176.Cap.Charges
import Erdos176.Cap.Partial
import Erdos176.Cap.Fourth
import Erdos176.Cap.Dichotomy

/-! An avoiding word has either a high truncated cost or a large total distance. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma even_bill (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=0) :
    (k:ℤ)^2-152*k-9 ≤ 6*bill k w f := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  linarith only [even_volume hp hw ha hg hh,charge_volume safe hk hw,
    full_lower safe (by omega),cost_both safe (by omega) hp hw ha]

lemma odd_bill (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    (k:ℤ)^2-240*k-25 ≤ 6*bill k w f ∨ (k:ℤ)^2-125*k-18 ≤ 16*distance k w f := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  rcases odd_alternative hp hw ha hg hh with h1|h2
  · left
    linarith only [h1,charge_volume safe hk hw,full_lower safe (by omega),
      cost_one safe (by omega) hp hw ha hh]
  · right
    rw [Nat.cast_add,Nat.cast_one] at h2
    have hi := (border_count hw hg (initial w)).2
    have hj := (border_count hw hg (later w)).2
    change _ ≤ 2*initialCount k w f+4*(k:ℤ) at hi
    change _ ≤ 2*laterCount k w f+4*(k:ℤ) at hj
    linarith only [h2,hi,hj,full_lower safe (by omega),initial_limit safe hk w,
      later_limit safe hk w,tally_odd safe hk hp hw ha hh,tally_late safe hk hp hw ha hh hc,
      Nat.cast_nonneg (α:=ℤ) k]

lemma first_budget (safe : Safe (k^2) k f) (hk : 7 ≤ k) (ho : k%2=1)
    (hp : k+1=2*h) {x : ℤ} (hx : x ≤ 6*bill k (model k h f) f) :
    (3*(k:ℤ)-5)*x ≤ 48*budget k f := by
  linarith only [bill_limit safe hk hp ho,mul_le_mul_of_nonneg_left hx
    (show (0:ℤ)≤3*k-5 by omega)]

lemma second_budget (safe : Safe (k^2) k f) (hk : 7 ≤ k) (ho : k%2=1)
    (hp : k+1=2*h) {x : ℤ} (hx : x ≤ 16*distance k (model k h f) f) :
    ((k:ℤ)-1)*x ≤ 16*(budget k f+2*(k+1:ℤ)) := by
  have he := distance_loss safe (by omega) hp
  have hl := loss_total safe.sign (by omega) ho
  have hh : 2*(h:ℤ) = k+1 := by omega
  linarith only [mul_le_mul_of_nonneg_left hx (show (0:ℤ)≤k-1 by omega),he,hl,hh]


end Erdos176.Cap
