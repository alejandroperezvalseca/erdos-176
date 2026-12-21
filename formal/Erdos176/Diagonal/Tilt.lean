import Erdos176.Diagonal.Costs
import Erdos176.Trim.Heavy

/-! Eliminate the alternating sum after paying for both tests inside the same strip. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma clean (p g e T a r W b : ℤ) (hp : 26 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p)
    (hr : 0 ≤ r) (ht : p^2-4 ≤ 2*T) (he : 4*e=2*T-g^2)
    (hi : r*(e+(2*g-p)*a) ≤ W+b*p*r)
    (hy : r*T ≤ r*(e+p*a)+2*W+2*b*p*r) :
    r*(3*p^2-20*b*p) ≤ 20*W := by
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ p by omega)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*g-p by omega)
  have h3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hr (show 0 ≤ g by omega))
  have h4 := congrArg (fun z => r*(p-g)*z) he
  have h5 := mul_le_mul_of_nonneg_left (Trim.cubic p g hp hl hu) hr
  apply le_of_mul_le_mul_left _ (show 0 < 4*g-p by omega)
  linarith only [h1,h2,h3,h4,h5]

lemma tilted_rows (safe : Safe (k^2) k f) (hk : 25 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (hl : tilted k f) (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-4*j-3)*(3*((k:ℤ)+1)^2-20*(2*Trim.width j+3)*((k:ℤ)+1)) ≤ 20*variance k j f := by
  let u := model k h f
  let F := maincol k f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hg : binary F := fun _ => safe.sign _
  have hx := sum_limit (flipped_binary hg) 0
  have hx' := (delta_bounds (flipOdd F) 0).1
  have hy := tilt_count hp hw ha hh hg
  have hz := missing_mass hp hw ha hg
  have he := even_total hp hw ha hh hg
  simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hi := primary_width safe (by omega) hp hh hj
  have hs := all_odd safe (by omega) hp hh hj hc
  have hc' : 2*(j:ℤ)+9 ≤ 2*(2*Trim.width j+3) := by unfold Trim.width;omega
  have hB := mul_le_mul_of_nonneg_right hc' (show 0 ≤ ((k:ℤ)+1)*((k:ℤ)-4*j-3) by positivity)
  refine clean _ (imbalance F) (amount F (doubles u)) (amount F univ)
    (evenFirst u).card _ _ (2*Trim.width j+3) (by omega) hl ?_ hr
    (large_total safe (by omega)) he ?_ ?_
  · unfold imbalance
    omega
  · exact (mul_le_mul_of_nonneg_left hy hr).trans hi
  · dsimp only [u,F] at *
    linarith only [mul_le_mul_of_nonneg_left hz hr,hs,hB]

end Erdos176.Diagonal
