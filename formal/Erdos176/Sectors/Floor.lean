import Erdos176.Sectors.Doubles

/-! Extra errors on the odd columns increase the floor for ordinary pairs. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

open Orbit Quartets Charges

def bonus (k D j : ℕ) :=
  ((D/2:ℕ):ℤ)*(((height k j/D:ℕ):ℤ)*(D-2:ℤ))

def tariff (k D : ℕ) : Price where
  bill _ := combinedBill ((k:ℤ)+1)
  floor j := evenFloor k j / 2 + 8*bonus k D j

lemma lower (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=0)
    (hj : 4*(2*j+2) ≤ k+1) (hr : r%2=1) (hd : r*D=k+1) (he : D%2=0) :
    (tariff k D).floor j ≤
      ∑ d ∈ initial (model k h f), combinedBill ((k:ℤ)+1) (remCount k h j f d) := by
  have hc := remaining safe hk hp hh j
  have ha := account hp hh (model_binary k h f) (model_anti hp f) f j
  have ht := balanced safe (by omega) hp hh (by unfold buffer;omega : buffer j ≤ k-1)
    (by omega : j ≤ k-1)
  have hu : 2*j+height k j/D*D ≤ k-1 := by
    have := Nat.div_mul_le_self (height k j) D
    unfold Center.height at *
    omega
  have hx : bonus k D j ≤ 2*∑ d, oddErrors k h j f d := odd_floor safe hd hr he hu h
  have hy : 2*(evenFloor k j / 2) ≤ Quartets.demand k j-12*((k:ℤ)+1) := by
    unfold evenFloor
    omega
  simp only [subtotal,sum_add_distrib,← mul_sum] at hc
  unfold Quartets.demand at hy
  simp only [tariff]
  linarith only [hc,ha,ht,hx,hy]

lemma covers (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=0)
    (hm : 8*M ≤ k+1) (hr : r%2=1) (hd : r*D=k+1) (he : D%2=0) :
    (tariff k D).Covers k h M f := by
  intro j hj
  have ha := lower safe hk hp hh (by omega : 4*(2*j+2) ≤ k+1) hr hd he
  have hx := distinguished hp (model_binary k h f) (model_anti hp f)
  have hz : combinedBill ((k:ℤ)+1) (remCount k h j f h)=0 := by
    rw [remCount,step2,double_h h hp,if_pos rfl]
    unfold combinedBill
    omega
  rw [← sum_erase_add _ _ hx,hz,add_zero] at ha
  refine ha.trans_eq (sum_congr rfl fun d hu => ?_)
  have hn : step2 d ≠ 0 :=
    fun h => (mem_erase.mp hu).1 (special_index hp (mem_erase.mp hu).2 h)
  rw [remCount,if_neg hn]
  rfl

#print axioms covers

end Erdos176.Sectors
