import Erdos176.Interior.Count

/-! Sum the first test with a truncated cost in each column. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

variable {d : ZMod (k+1)}

lemma single (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hw : binary w)
    (hj : j+3 ≤ k) (hd : d ∈ initial w) :
    limited (maincol k f) d ≤
    unitCost k w (mask k j w f) d + unitCost k w (mask k j w f) (step2 d) +
    tolls k f d + 8*((j:ℤ)+3) + 2*delta (maincol k f) d-4*countStep k w f d := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := (border_count hw hg {d}).1
  rw [amount,sum_singleton] at hx
  change 2*countStep k w f d ≤ _ at hx
  have hc := count safe hk hj hd
  have he := tolls_nonneg safe (by omega) d
  have hm := misses_nonneg w (mask k j w f) d.val
  have hm' := misses_nonneg w (mask k j w f) (step2 d).val
  unfold limited unitCost
  omega

lemma total (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hj : j+3 ≤ k) :
    volume (maincol k f) (initial (model k h f)) ≤
      (∑ d ∈ initial (model k h f), (charge k h j f d + charge k h j f (step2 d))) +
      (4*j+24)*((k:ℤ)+1) := by
  let w := model k h f
  have hw : binary w := model_binary k h f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hh := sum_le_sum (s:=initial w) (fun _ hd => single safe hk hw hj hd)
  have he := (border_count hw hg (initial w)).2
  have hc : (initial w).card = h := count_initial hp hw (model_anti hp f)
  have hp' : (k:ℤ)+1 = 2*h := by omega
  have hp'' := congrArg (fun x : ℤ => 4*(j+3)*x) hp'
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,steps_add,sum_const,
    nsmul_eq_mul,hc] at hh
  unfold amount at he
  change volume _ (initial w) ≤ (∑ d ∈ initial w,
    (unitCost k w (mask k j w f) d + unitCost k w (mask k j w f) (step2 d))) + _
  rw [volume,sum_add_distrib]
  linarith only [he,hh,hp'',tolls_total safe (by omega) (initial w)]

lemma from_volume (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1)
    {r : ℤ} (hr : 0 ≤ r)
    (hv : (k:ℤ)^2-1 ≤ r*volume (maincol k f) (initial (model k h f))) :
    ((k:ℤ)-4*j-3)*((k:ℤ)^2-1-r*(4*j+24)*(k+1)) ≤ 2*r*variance k j f := by
  have hh := mul_le_mul_of_nonneg_left (total safe hk hp (show j+3 ≤ k by omega)) hr
  have h1 := mul_le_mul_of_nonneg_left (hv.trans hh) (show (0:ℤ) ≤ k-4*j-3 by omega)
  have h2 := mul_le_mul_of_nonneg_left (group_price safe (by omega) hp hj) hr
  linarith only [h1,h2]

lemma strip_even (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-99-20*j)*k^2 ≤ 8*variance k j f := by
  have hw := model_binary k h f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hv := even_volume hp hw (model_anti hp f) hg hh
  have he := full_lower safe (by omega)
  have hu := from_volume safe hk hp hj (r:=4) (by decide) (by linarith only [hv,he])
  have hx : 0 ≤ (4*(j:ℤ)+2)*4*(4*j+24)*k-k + (4*j+3)*(1+4*(4*j+24)) := by
    have hl : 0 ≤ (16*(j:ℤ)^2+104*j)*4*k + 191*k + (4*j+3)*(1+4*(4*j+24)) := by positivity
    linarith only [hl]
  linarith only [hu,hx]

end Erdos176.Interior
