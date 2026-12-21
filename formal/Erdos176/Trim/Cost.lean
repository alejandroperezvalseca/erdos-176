import Erdos176.Trim.Closer
import Erdos176.Residual.Compare

/-! Improved interior variance estimates via the shorter discarded ends. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

open Residual
variable {d : ZMod (k+1)}

def width (j : ℕ) : ℤ := ((j-2:ℕ):ℤ)+3

lemma single_cost (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hw : binary w)
    (hj : j+3 ≤ k) (hd : d ∈ initial w) :
    limited (maincol k f) d ≤
    unitCost k w (mask k j w f) d + unitCost k w (mask k j w f) (step2 d) +
    tolls k f d + (8*width j+4) := by
  have hc := trimmed_count safe hk hj hd
  have hx := first_omitted safe hw d
  have he := tolls_nonneg safe (by omega) d
  have hm := misses_nonneg w (mask k j w f) d.val
  have hm' := misses_nonneg w (mask k j w f) (step2 d).val
  unfold limited unitCost width
  omega

lemma initial_cost (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hj : j+3 ≤ k) :
    volume (maincol k f) (initial (model k h f)) ≤
      (∑ d ∈ initial (model k h f), (charge k h j f d + charge k h j f (step2 d))) +
      (4*width j+6)*((k:ℤ)+1) := by
  let w := model k h f
  have hw : binary w := model_binary k h f
  have hh := sum_le_sum (s:=initial w) (fun _ hd => single_cost safe hk hw hj hd)
  have hc : (initial w).card = h := count_initial hp hw (model_anti hp f)
  have hp' : (k:ℤ)+1 = 2*h := by omega
  have hp'' := congrArg (fun x : ℤ => (4*width j+2)*x) hp'
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hc] at hh
  change volume _ (initial w) ≤ (∑ d ∈ initial w,
    (unitCost k w (mask k j w f) d + unitCost k w (mask k j w f) (step2 d))) + _
  rw [volume,sum_add_distrib]
  linarith only [hh,hp'',tolls_total safe (by omega) (initial w)]

lemma even_rows (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    lower k 1 (42+16*((2-j:ℕ):ℤ)) 16 0 j ≤ 8*variance k j f := by
  have hw := model_binary k h f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hv := even_volume hp hw (model_anti hp f) hg hh
  have he := full_lower safe (by omega)
  have hs : (k:ℤ)^2-1 ≤ 4*volume (maincol k f) (initial (model k h f)) :=
    by linarith only [hv,he]
  have hx := initial_cost safe hk hp (show j+3 ≤ k by omega)
  rw [show width j = (j:ℤ)+1+((2-j:ℕ):ℤ) by unfold width;omega] at hx
  have hm : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold lower factor
  linarith only [mul_le_mul_of_nonneg_left hs hm,mul_le_mul_of_nonneg_left hx hm,
    group_price safe (by omega) hp hj]

lemma light_rows (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : low k h f) (hj : 4*(2*j+2) ≤ k+1) :
    lower k 1 (45+18*((2-j:ℕ):ℤ)) 18 9 j ≤ 9*variance k j f := by
  have hx := initial_cost safe hk hp (show j+3 ≤ k by omega)
  rw [show width j = (j:ℤ)+1+((2-j:ℕ):ℤ) by unfold width;omega] at hx
  have hm : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold low at hh
  unfold lower factor
  linarith only [mul_le_mul_of_nonneg_left hh hm,mul_le_mul_of_nonneg_left hx hm,
    group_price safe (by omega) hp hj]

end Erdos176.Trim
