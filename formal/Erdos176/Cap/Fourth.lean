import Erdos176.Cap.Mass

/-! Even half-periods admit a lower bound with all contributions truncated. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def paid [NeZero p] (w G : ZMod p → ℤ) (d : ZMod p) :=
  if allowed w d then 0 else limited G d

variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma two_quarters (hg : binary G) (d u : ZMod p) (hu : u+u=(h:ZMod p))
    (hp : p=2*h) :
    delta G d+delta G (d+u)+delta G (d+h)+delta G (d+u+h) ≤
      2*(limited G d + limited G (d+u)) := by
  have h1 := compare_delta hg d u
  have h2 := compare_delta hg (d+u) u
  have h3 := compare_delta hg (d+h) u
  have h4 := compare_delta hg (d+u+h) u
  rw [add_assoc,hu] at h2
  rw [show d+h+u=d+u+h by ring] at h3
  rw [show d+u+h+u=d by
    rw [show d+u+h+u=d+(u+u+(h:ZMod p)) by ring,hu,double_h h hp,add_zero]] at h4
  have := delta_bounds G d
  have := delta_bounds G (d+u)
  have := delta_bounds G (d+h)
  have := delta_bounds G (d+u+h)
  unfold limited
  omega

lemma group_four (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (u : ZMod p) (hu : u+u = (h:ZMod p)) (d : ZMod p) :
    delta G d+delta G (d+u)+delta G (d+h)+delta G (d+u+h) ≤
      2*(paid w G d+paid w G (d+u)+paid w G (d+h)+paid w G (d+u+h)) := by
  have h0 := two_quarters hg d u hu hp
  have h1 := two_quarters hg (d+u) u hu hp
  have h2 := two_quarters hg (d+h) u hu hp
  have h3 := two_quarters hg (d+u+h) u hu hp
  have h4 (z : ZMod p) : z+h+h=z := by rw [add_assoc,double_h h hp,add_zero]
  have h5 (z : ZMod p) : z+u+u=z+h := by rw [add_assoc,hu]
  have h6 (z : ZMod p) : z+h+u=z+u+h := by ring
  simp only [h4,h5,h6] at h1 h2 h3
  unfold paid
  simp only [opp_iff hw ha hp]
  by_cases h7 : allowed w d <;> by_cases h8 : allowed w (d+u) <;>
    simp only [h7,h8,not_true_eq_false,not_false_eq_true,if_false,if_true] <;> omega

lemma even_volume (hp : p=2*h) (hw : binary w) (ha : anti w h) (hg : binary G)
    (hh : h%2=0) :
    amount G univ ≤ 2*volume G (initial w) := by
  let u := ((h/2 : ℕ):ZMod p)
  have hu : u+u = (h:ZMod p) := by
    unfold u
    rw [← Nat.cast_add,show h/2+h/2=h by omega]
  have H := sum_le_sum (s:=univ) (fun d _ => group_four hp hw ha hg u hu d)
  have hs (g : ZMod p → ℤ) : (∑ d, g (d+u+h)) = ∑ d, g d := by
    simp_rw [add_assoc]
    exact shift_sum _ _
  simp only [← mul_sum,sum_add_distrib,hs,shift_sum] at H
  have hh' : (∑ d, paid w G d) = volume G (initial w) := by
    simp only [volume,initial,sum_filter,paid,ite_not]
  unfold amount
  linarith only [H,hh']


end Erdos176.Cap
