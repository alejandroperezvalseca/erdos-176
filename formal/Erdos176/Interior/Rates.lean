import Erdos176.Interior.Mask

/-!
One of each pair of columns may be used twice. Keeping its excess charge
inside the quadratic loss avoids an additive penalty for every column.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

def charge (k h j : ℕ) (f : ℕ → ℤ) : ZMod (k+1) → ℤ :=
  unitCost k (model k h f) (mask k j (model k h f) f)

def mass (k j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  spread k j f d.val

lemma mass_total (k j : ℕ) (f : ℕ → ℤ) : ∑ d, mass k j f d = variance k j f := by
  rw [← sum_range_cycle]
  exact sum_congr rfl fun d hd => by rw [mass,val_cast d (mem_range.mp hd)]

lemma near (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j < k)
    (d : ZMod (k+1)) :
    charge k h j f d ≤ charge k h j f (d+(h:ZMod (k+1))) + 4*(2*j+2) := by
  let e := d+(h:ZMod (k+1))
  let w := model k h f
  have hw : binary w := model_binary k h f
  have hh : unitCost k w f d ≤ unitCost k w f e + 8 :=
    near_prices safe hk hp hw (model_anti hp f) d
  have ht := fewer k j d.val w f
  have hd := fewer_lower hw safe.sign hj (ZMod.val_lt e)
  change unitCost k w (mask k j w f) d ≤ unitCost k w (mask k j w f) e + _
  unfold unitCost at *
  omega

lemma clip (p a m : ℤ) (ha : 4*a ≤ p) (hm : 2*m ≤ p) :
    min (4*m) p * (4*(p-a)-min (4*m) p) ≤ 16*m*(p-a-m) := by
  rcases le_total (4*m) p with h|h
  · rw [min_eq_left h]; exact le_of_eq (by ring)
  rw [min_eq_right h]
  linarith only [mul_nonneg (show 0≤4*m-p by omega)
    (show 0≤4*(p-a)-p-4*m by omega)]

lemma charge_price (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    charge k h j f d * (4*(height k j:ℤ)-charge k h j f d) ≤ 4*mass k j f d := by
  let w := model k h f
  let g := mask k j w f
  let m := misses k w g d.val
  have hd := ZMod.val_lt d
  have hu : 2*misses k w f d.val ≤ (k:ℤ)+1 := by
    by_cases h : d.val<h
    · exact (nearest_half safe hk hp d.val h).1
    have hh := (nearest_half safe hk hp (d.val-((k+1)/2)) (by omega)).2
    rwa [show _+(d.val-((k+1)/2))=d.val by omega] at hh
  have hl : 2*m ≤ (k:ℤ)+1 := by
    have hh : m ≤ misses k w f d.val := fewer _ _ _ _ _
    omega
  have he : 2*m = (height k j:ℤ)-w d.val*column k j f d.val :=
    misses_in (model_binary k h f) safe.sign (by omega) hd
  have he' := congrArg (fun x : ℤ => ((height k j:ℤ)-x)^2) he
  have hh := clip ((k:ℤ)+1) (2*j+2) m (by omega) hl
  rw [show (k:ℤ)+1-(2*j+2)=(height k j:ℤ) by unfold height; omega] at hh
  change min (4*m) _ * (_-min (4*m) _) ≤ 4*((height k j:ℤ)^2-column k j f d.val^2)
  have hw : binary w := model_binary k h f
  rcases hw d.val with hb|hb <;> rw [hb] at he' <;> linarith only [hh,he']

lemma pair_price (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    ((k:ℤ)+1-2*(2*j+2))*(2*charge k h j f d + charge k h j f (d+(h:ZMod (k+1)))) ≤
    2*(mass k j f d+mass k j f (d+(h:ZMod (k+1)))) := by
  let e := d+(h:ZMod (k+1))
  let x := charge k h j f d
  let y := charge k h j f e
  have hx : 0 ≤ x := price_pos _ _ _ _
  have hy : 0 ≤ y := price_pos _ _ _ _
  have h1 : x ≤ (k:ℤ)+1 := min_le_right _ _
  have h2 : y ≤ (k:ℤ)+1 := min_le_right _ _
  have h3 : x ≤ y+4*(2*j+2) := near safe hk hp (by omega) d
  have h4 := mul_nonneg hx (show 0≤y+4*(2*j+2)-x by omega)
  have h5 := mul_nonneg hy (show 0≤2*((k:ℤ)+1)-x-y by omega)
  have ha := charge_price safe hk hp hj d
  have hb := charge_price safe hk hp hj e
  rw [height_int (by omega : 2*j<k)] at ha hb
  dsimp only [x,y,e] at h4 h5 hb
  linarith only [ha,hb,h4,h5]

lemma group_price (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)+1-2*(2*j+2)) *
      ∑ d ∈ initial (model k h f), (charge k h j f d + charge k h j f (step2 d))
      ≤ 2*variance k j f := by
  let w := model k h f
  let u := charge k h j f
  have hw : binary w := model_binary k h f
  have ha : anti w h := model_anti hp f
  have hs := sum_le_sum (s:=initial w) (fun d _ => pair_price safe hk hp hj d)
  have hspl (F : ZMod (k+1) → ℤ) :=
    half_split hp (initial_sep hp hw ha) (count_initial hp hw ha) F
  have ht : (∑ d ∈ doubles w, u d) ≤ ∑ d, u d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => price_pos _ _ _ _)
  rw [doubles,sum_image (inj_initial hp hw ha),← hspl] at ht
  simp only [← mul_sum,sum_add_distrib] at hs
  rw [hspl (mass k j f),mass_total] at hs
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℤ)+1-2*(2*j+2) by omega)
  change _ * (∑ d ∈ initial w, (u d+u (step2 d))) ≤ _
  rw [sum_add_distrib]
  dsimp only [u] at hh ⊢
  linarith only [hh,hs]

end Erdos176.Interior
