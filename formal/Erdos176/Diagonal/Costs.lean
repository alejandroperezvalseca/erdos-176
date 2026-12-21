import Erdos176.Diagonal.Count
import Erdos176.Diagonal.Sector

/-! For an odd failing shift, each of the four roles contributes one column. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def groupCost (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  errors k h j f d + errors k h j f (mult (k+1) 2 d) +
  errors k h j f (mult (k+1) 3 d) + errors k h j f (mult (k+1) 4 d)

lemma one_shift (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hj : j+3 ≤ k)
    (hd : d ∈ oddFail (model k h f)) :
    2*delta (maincol k f) d ≤
    4*groupCost k h j f d + tolls k f d + (8*(j:ℤ)+28) := by
  let u := model k h f
  let g := mask k j u f
  have hh := sum_le_sum (s:=range k) (fun i hi => sum_le_sum (s:=range k) (fun v hv =>
    pay_shared safe hk hd (mem_range.mp hi) (mem_range.mp hv) j))
  have he (t : ℕ) : Set.InjOn (mult (k+1) t) (↑({d} : Finset (ZMod (k+1)))) := by
    intro x hx y hy _
    simp only [mem_coe,mem_singleton] at hx hy
    exact hx.trans hy.symm
  have h1 := role_limit u g {d} 1 (fun _ => true) hk (by intro;simp [valid]) (he _)
  have h2 := role_limit u g {d} 2 (atTwo u) hk (by intro;simp [valid]) (he _)
  have h3 := role_limit u g {d} 3 (atThree u) hk (by intro;unfold valid;omega) (he _)
  have h4 := role_limit u g {d} 4 (fun _ => false) hk (by intro;simp [valid]) (he _)
  rw [times_one,image_singleton,id_eq,one_column] at h1
  rw [image_singleton,one_column] at h2 h3 h4
  have hm := first_omitted safe (model_binary k h f) d
  simp only [← mul_sum,sharedCost,sum_add_distrib] at hh
  unfold countStep Grid.square at hm
  unfold groupCost errors tolls
  dsimp only [g,u] at h1 h2 h3 h4
  linarith only [hm,hh,h1,h2,h3,h4,edge_total hj (model k h f) f d]

lemma four_roles (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) (hs : separate S h) :
    ((k:ℤ)-4*j-3)*(∑ d ∈ S, groupCost k h j f d) ≤ variance k j f := by
  have hs' := even_sep hp hh S 2 (Or.inl rfl)
  have hi : Set.InjOn (mult (k+1) 4) (S : Set (ZMod (k+1))) := by
    rw [times_four]
    intro a ha b hb he
    apply double_injective hp hs ha hb
    exact double_injective hp hs' (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) he
  have ha := part_budget safe (by omega) hp hj hs
  have hb := multiplied_budget safe (by omega) hp hj 2 hs' (double_injective hp hs)
  have hd := multiplied_budget safe (by omega) hp hj 3 (triple_sep hp hs hc)
    (triple_injective hc).injOn
  have he := multiplied_budget safe (by omega) hp hj 4 (even_sep hp hh S 4 (Or.inr rfl)) hi
  simp only [groupCost,sum_add_distrib]
  linarith only [ha,hb,hd,he]

lemma all_odd (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) :
    ((k:ℤ)-4*j-3)*amount (maincol k f) (oddFail (model k h f)) ≤
      2*variance k j f + (2*(j:ℤ)+9)*((k:ℤ)+1)*((k:ℤ)-4*j-3) := by
  let S := oddFail (model k h f)
  have hs : separate S h := oddFail_sep hp (model_binary k h f) (model_anti hp f) hh
  have hn := at_most_half hp hs
  have he := sum_le_sum (s:=S) (fun d hd => one_shift safe hk (by omega : j+3 ≤ k) hd)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at he
  have ht := four_roles safe hk hp hh hj hc hs
  have hr : 0 ≤ (k:ℤ)-4*j-3 := by omega
  have hz : 2*amount (maincol k f) S ≤ 4*(∑ d ∈ S, groupCost k h j f d) +
      (4*(j:ℤ)+18)*((k:ℤ)+1) := by
    unfold amount
    have hu := mul_le_mul_of_nonneg_right (show 2*(S.card:ℤ) ≤ k+1 by omega)
      (show 0 ≤ 4*(j:ℤ)+14 by positivity)
    linarith only [he,hu,tolls_total safe (by omega) S]
  change _*amount (maincol k f) S ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_left hz hr]

end Erdos176.Diagonal
