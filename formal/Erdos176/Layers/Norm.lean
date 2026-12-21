import Erdos176.Layers.Alignment
import Erdos176.Layers.Projection

/-! Combine the two orientations and charge each remaining row against the matching correlation. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {v : ℕ → ℤ} {B : ℤ}

def mainTerm (k : ℕ) (v : ℕ → ℤ) (f : ℕ → ℤ) (j : ℕ) :=
  v j*((k:ℤ)*height k j*v j)*variance k j f

def share (k : ℕ) (B : ℤ) (v : ℕ → ℤ) (f : ℕ → ℤ) (j i : ℕ) :=
  2*v j*((min i j:ℕ)*(height k i:ℤ)*v i)*variance k j f -
    v j*(saving k j i*height k i*v i)*balance k j f+
    k*B*(v j*termIn k j i f)

lemma share_upper (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k)
    (hv : ∀ i, 0 ≤ v i) (hi : v i ≤ B) :
    v j*v i * side k j i f ≤ share k B v f j i := by
  have he : (height k i:ℤ)*v i ≤ k*B :=
    mul_le_mul (show (height k i:ℤ) ≤ k by unfold height;omega) hi (hv i) (by omega)
  have hc := mul_le_mul_of_nonneg_right he
    (mul_nonneg (hv j) (entry_nonneg safe hk hj i))
  unfold share side
  linarith only [hc]

lemma align_weight (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 4*M ≤ k+1)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0) (hu : ∀ i ∈ range M, v i ≤ B)
    (hi : i ∈ range M) (hj : j ∈ range M) :
    v j*v i*Mirror.align k i j f ≤
      (if i=j then mainTerm k v f j else 0)+share k B v f j i+share k B v f i j := by
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have he : v j*v i*Mirror.align k i j f ≤ v j*v i*entry k i j f := by
    by_cases h : i=0 ∨ j=0
    · rcases h with h|h <;> simp [h,hz]
    exact mul_le_mul_of_nonneg_left (align_bound safe hm hi' hj' (by omega) (by omega))
      (mul_nonneg (hv j) (hv i))
  rw [entry,mul_add,mul_add] at he
  refine he.trans (add_le_add (add_le_add ?_ (share_upper safe hk (by omega) hv (hu i hi))) ?_)
  · unfold mainTerm
    split_ifs with h
    · subst i;exact le_of_eq (by ring)
    · simp
  rw [mul_comm (v j)]
  exact share_upper safe hk (by omega) hv (hu j hj)

lemma norm (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 4*M ≤ k+1)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0) (hu : ∀ i ∈ range M, v i ≤ B) :
    (∑ P ∈ field k, Mirror.both k M v f P ^2) ≤
      2*∑ j ∈ range M, capacity k M B v f j := by
  rw [Mirror.square hk]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  have he := sum_le_sum (s:=range M) fun _ hj => sum_le_sum (s:=range M) fun _ hi =>
    align_weight safe hk hm hv hz hu hi hj
  refine he.trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq']
  rw [sum_comm (f:=fun i j => share k B v f j i)]
  have hh (j : ℕ) (hj : j ∈ range M) :
      (if j ∈ range M then mainTerm k v f j else 0)=mainTerm k v f j := if_pos hj
  rw [sum_congr rfl hh,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [capacity,costW,costA,mainTerm,share,past,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum]
  ring

#print axioms norm

end Erdos176.Layers
