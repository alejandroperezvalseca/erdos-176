import Erdos176.Layers.Total

/-! Remove the half-period pair before applying the cyclic shift estimates. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Grid Cap Interior Trim Interlace Distinguished
variable {d : ZMod (k+1)} {g : Choice} {w floors : ℕ → ℤ}

lemma even_paid (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=0)
    (hj : 4*(2*j+2) ≤ k+1) (g : Choice) (w : ℕ → ℤ) :
    evenFloor k j ≤ paid (row g k w j) k h j f := by
  have he := Orbit.total_reduced safe hk hp hh hj
  have hd := distinguished hp (model_binary k h f) (model_anti hp f)
  have heq : Quartets.amountDue ((k:ℤ)+1) (Orbit.remCount k h j f h)=0 := by
    rw [Orbit.remCount,step2,double_h h hp,if_pos rfl]
    unfold Quartets.amountDue
    omega
  rw [← sum_erase_add _ _ hd,heq,add_zero,mul_sum] at he
  refine he.trans_eq (sum_congr rfl fun d hu => ?_)
  have hz : step2 d ≠ 0 :=
    fun h => (mem_erase.mp hu).1 (Orbit.special_index hp (mem_erase.mp hu).2 h)
  rw [Orbit.remCount,if_neg hz]
  simp only [row, Row.due, decide_eq_true (by omega : k%4=3), if_true,
    Quartets.amountDue,Nat.cast_add,Nat.cast_one]

lemma odd_paid (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (g : Choice) (w : ℕ → ℤ) :
    variance k j f-2*(height k j:ℤ)^2 ≤ paid (row g k w j) k h j f := by
  have hd := distinguished hp (model_binary k h f) (model_anti hp f)
  have hu : jointMass k h j f h ≤ 2*(height k j:ℤ)^2 := by
    unfold jointMass mass spread
    linarith only [sq_nonneg (column k j f (h:ZMod (k+1)).val),
      sq_nonneg (column k j f ((h:ZMod (k+1))+h).val)]
  rw [← joint_sum hp (model_binary k h f) (model_anti hp f),← sum_erase_add _ _ hd]
  refine le_trans (by unfold group;linarith only [hu] :
    _ ≤ ∑ d ∈ (group k h f).erase (h:ZMod (k+1)), jointMass k h j f d) ?_
  apply sum_le_sum
  intro d _
  have hx := (skew_bounds safe (by omega) hp (by omega : 2*j < k) d).2.2.2
  rw [Row.due, if_neg (by simp [row, show k%4=1 by omega]),span_eq g w (by omega),
    height_int (by omega : 2*j < k)]
  linarith only [hx,sq_nonneg (skewCount k h j f d)]

lemma odd_floors (safe : Safe (k^2) k f) (hk : 163 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1)) (g : Choice) (w : ℕ → ℤ) :
    (∀ j, 4*(2*j+2) ≤ k+1 → heavyFloor k j ≤ paid (row g k w j) k h j f) ∨
    (∀ j, 4*(2*j+2) ≤ k+1 → biasFloor k j ≤ paid (row g k w j) k h j f) := by
  by_cases hu : tilted k f ∨ (k:ℤ)+1 ≤ 2*imbalance (second k h f)
  · left
    intro j hj
    have he : tiltedPrice k j ≤ 20*variance k j f := by
      rcases hu with hu|hu
      · exact Distinguished.first safe hk hp hh hc hu hj
      exact moved safe hk hp hh hc hu hj
    exact le_trans (sub_le_sub (show tiltedPrice k j/20 ≤ variance k j f by omega) le_rfl)
      (odd_paid safe (by omega) hp hh hj g w)
  right
  intro j hj
  unfold tilted at hu
  have he := Bias.lower safe (by omega) hp hh hj (by omega) (by omega)
  exact (sub_le_sub he le_rfl).trans (odd_paid safe (by omega) hp hh hj g w)

#print axioms odd_floors

end Erdos176.Layers
