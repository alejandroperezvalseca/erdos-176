import Erdos176.Charges.Chain

/-! Retain both truncations until the final comparison in the case of small alternating sums. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

def amountW (k j : ℕ) (m : ℤ) := 2*m*(2*((k:ℤ)-1-2*j)-m)

lemma surplus (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j<k) :
    variance k j f-2*((k:ℤ)-1-2*j)^2 ≤ stock k h j f (amountW k j) := by
  have hd : (h:ZMod (k+1)) ∈ initial (model k h f) :=
    distinguished hp (model_binary k h f) (model_anti hp f)
  have hu : jointMass k h j f h ≤ 2*((k:ℤ)-1-2*j)^2 := by
    unfold jointMass mass spread
    rw [height_int hj]
    linarith only [sq_nonneg (column k j f (h:ZMod (k+1)).val),
      sq_nonneg (column k j f ((h:ZMod (k+1))+h).val)]
  rw [← joint_sum hp (model_binary k h f) (model_anti hp f),← sum_erase_add _ _ hd]
  refine le_trans (by unfold group;linarith only [hu] :
    _ ≤ ∑ d ∈ (group k h f).erase (h:ZMod (k+1)), jointMass k h j f d) ?_
  apply sum_le_sum
  intro d _
  have hx := (skew_bounds safe hk hp hj d).2.2.2
  unfold amountW
  linarith only [hx,sq_nonneg (skewCount k h j f d)]

def divisor (k r : ℕ) : Price where
  bill := amountW k
  floor j := ((k:ℤ)+1)*Odd.stripPrice k r j/r-2*((k:ℤ)-1-2*j)^2

lemma divisor_covers (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hr : 2 ≤ r) (ho : r%2=1) (hd : r ∣ k+1) (hm : 2*M ≤ k) :
    (divisor k r).Covers k h M f := by
  intro j hj
  have hh : 2*j<k := by omega
  have hu := Odd.strip_odd safe hr ho hd hk hh
  have hb : (0:ℤ)<r := by omega
  rw [mul_comm (r:ℤ)] at hu
  have he := (Int.ediv_le_ediv hb hu).trans_eq (Int.mul_ediv_cancel _ hb.ne')
  exact (sub_le_sub he le_rfl).trans (surplus safe hk hp hh)

def weight (k j : ℕ) := ((k:ℤ)-4*j-3)*((k:ℤ)-1-2*j)
def bias (j : ℕ) := 9*((buffer j:ℤ)-j)

def light (k : ℕ) : Price where
  bill j m := weight k j*Truncation.due ((k:ℤ)+1) m+bias j*amountW k j m
  floor j := weight k j*(((k:ℤ)+1)^2-8-9*((buffer j:ℤ)+j+3)*((k:ℤ)+1)-4*((k:ℤ)+1))-
      bias j*(((k:ℤ)-4*j-3)*((k:ℤ)+1)*(2*j+2)+2*((k:ℤ)-1-2*j)^2)

lemma light_covers (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=1) (hm : 8*M ≤ k+1)
    (h0 : 2*imbalance (maincol k f) ≤ (k:ℤ)+1)
    (h1 : 2*imbalance (second k h f) ≤ (k:ℤ)+1) :
    (light k).Covers k h M f := by
  intro j hj
  have hd : (h:ZMod (k+1)) ∈ initial (model k h f) :=
    distinguished hp (model_binary k h f) (model_anti hp f)
  have hx : 4*(2*j+2) ≤ k+1 := by omega
  have hn : 0 ≤ weight k j :=
    mul_nonneg (by omega) (by omega)
  have ht : 0 ≤ bias j := by unfold bias buffer;omega
  have he := Bias.fee_only safe hk hp hh hx h0 h1
  rw [← sum_erase_add _ _ hd,add_sub_cancel_right] at he
  have hz := mul_le_mul_of_nonneg_left he hn
  have hu := mul_le_mul_of_nonneg_left (Bias.biased safe (by omega) hp hh hx) ht
  have hc := mul_le_mul_of_nonneg_left (surplus safe (by omega) hp (by omega : 2*j<k)) ht
  simp only [light,stock,group,Truncation.fee,sum_add_distrib,← mul_sum,weight,bias] at hz hu hc ⊢
  linarith only [hz,hu,hc]

#print axioms light_covers

end Erdos176.Charges
