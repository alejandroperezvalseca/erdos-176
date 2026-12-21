import Erdos176.Orbit.Charge

/-! Use the variance of the deleted pair directly. -/
namespace Erdos176.Orbit
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Quartets Distinguished
variable {u : ZMod (k+1)}

lemma repeated (hp : k+1=2*h) (hw : binary w) (ha : anti w h)
    (j : ℕ) (f : ℕ → ℤ) :
    (∑ d ∈ initial w, shared ((k:ℤ)+1) (remCount k h j f (step2 d))) ≤
      2*∑ d ∈ initial w, shared ((k:ℤ)+1) (remCount k h j f d) := by
  let H (d : ZMod (k+1)) := shared ((k:ℤ)+1) (remCount k h j f d)
  have he (d : ZMod (k+1)) : 0 ≤ H d := by
    have := rem_ge f h j d
    unfold H shared
    omega
  have hh (d : ZMod (k+1)) : H (d+h) = H d := by unfold H;rw [rem_opposite hp]
  have hx := sum_le_sum_of_subset_of_nonneg (f:=H) (subset_univ (doubles w)) (fun d _ _ => he d)
  rw [doubles,sum_image (inj_initial hp hw ha),
    ← half_split hp (initial_sep hp hw ha) (count_initial hp hw ha) H] at hx
  simp_rw [hh] at hx
  rw [two_mul]
  exact hx

lemma total_reduced (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    Quartets.demand k j-12*((k:ℤ)+1) ≤ 2*∑ d ∈ initial (model k h f), amountDue ((k:ℤ)+1) (remCount k h j f d) := by
  let u := model k h f
  have he := remaining safe hk hp hh j
  have hd := repeated hp (model_binary k h f) (model_anti hp f) j f
  have ht := balanced safe (by omega) hp hh (by unfold buffer;omega : buffer j ≤ k-1)
    (by omega : j ≤ k-1)
  have hx : (∑ d ∈ initial u, (Quartets.single ((k:ℤ)+1) (remCount k h j f d) +
      2*shared ((k:ℤ)+1) (remCount k h j f d))) =
      4*∑ d ∈ initial u, amountDue ((k:ℤ)+1) (remCount k h j f d) := by
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by unfold Quartets.single shared amountDue;ring
  simp only [subtotal,sum_add_distrib,← mul_sum] at he hx
  unfold Quartets.demand
  dsimp only [u] at hx
  linarith only [he,hd,ht,hx]


lemma folded (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    rate ((k:ℤ)+1) (2*j+2)*amountDue ((k:ℤ)+1) (remCount k h j f d) ≤
    360*((k:ℤ)+1)*jointMass k h j f d := by
  have he := paired_bill safe (by omega) hp hj d
  unfold remCount
  split
  · have hm := pairCount_ge f h j d
    have hc : amountDue ((k:ℤ)+1) 0 ≤ amountDue ((k:ℤ)+1) (pairCount k h j f d) := by
      unfold amountDue
      omega
    exact (mul_le_mul_of_nonneg_left hc (Quartets.rate_ge (by omega) (by omega))).trans he
  exact he

def price (k j : ℕ) :=
  rate ((k:ℤ)+1) (2*j+2)*(Quartets.demand k j-12*((k:ℤ)+1))+720*((k:ℤ)+1)*special k j

lemma lower (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    price k j ≤ 720*((k:ℤ)+1)*variance k j f := by
  have hd := distinguished hp (model_binary k h f) (model_anti hp f)
  have he := gain_at hd (fun d _ => folded safe hk hp hj d)
  rw [← mul_sum,← mul_sum,joint_sum hp (model_binary k h f) (model_anti hp f)] at he
  have hz : amountDue ((k:ℤ)+1) (remCount k h j f h)=0 := by
    rw [remCount,step2,double_h h hp,if_pos rfl]
    unfold amountDue
    omega
  rw [hz] at he
  have hx := total_reduced safe hk hp hh hj
  have hr : 0 ≤ rate ((k:ℤ)+1) (2*j+2) := Quartets.rate_ge (by omega) (by omega)
  have hs := special_le safe hp (by omega : 2*j<k)
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hx hr,he,mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (k:ℤ)+1 by omega)]

#print axioms lower

end Erdos176.Orbit
