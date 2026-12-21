import Erdos176.Mirror.Opposite
import Erdos176.Center.Products

/-!
Each pair of slots contributes two terms to the norm, one from each
orientation. The diagonal has a saving which pays for some of the omissions.
-/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

def align (k i j : ℕ) (f : ℕ → ℤ) :=
  ∑ P ∈ field k, (test k j f P*test k i f P+test k j f P*test k i f (flipped k P))

lemma swap (hk : 1 ≤ k) (f : ℕ → ℤ) (i j : ℕ) :
    align k i j f = align k j i f := by
  unfold align
  rw [sum_add_distrib,sum_add_distrib,← flip_sum hk (fun P => test k j f P*test k i f (flipped k P))]
  simp only [flipped_twice,mul_comm]

def rate (e : ℕ → ℕ) (j i : ℕ) : ℤ :=
  if i < j then 2+2*rim i else if j=i then (rim i:ℤ)+e i-i else 2*e j

lemma rate_nonneg (e : ℕ → ℕ) (j i : ℕ) : 0 ≤ rate e j i := by
  unfold rate rim
  split_ifs <;> omega

variable {e : ℕ → ℕ}

def share (k : ℕ) (e : ℕ → ℕ) (i j : ℕ) (f : ℕ → ℤ) :=
  ((if i=j then (k:ℤ) else 0)+rate e j i)*variance k j f + rate e i j*variance k i f

lemma different (safe : Safe (k^2) k f) (hi : i < j) (hj : 4*(j+1) ≤ k+1)
    (hr : k^2 ≤ (k-i)*(k+e i)) :
    align k i j f ≤ k*share k e i j f := by
  have hh := opposite safe hi.le hj hr
  have hs := test_cross safe (by omega) (by omega : j ≤ k) hi
  have hv := var_pos safe.sign k j
  have hp := var_pos safe.sign k i
  have h1 := mul_le_mul_of_nonneg_right (show (height k i:ℤ) ≤ k by unfold height; omega)
    (show (0:ℤ) ≤ (2+2*rim i)*variance k j f by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show (height k j:ℤ) ≤ k by unfold height; omega)
    (show (0:ℤ) ≤ 2*e i*variance k i f by positivity)
  rw [align,sum_add_distrib]
  simp only [share,rate,if_neg hi.ne,if_neg (not_lt.mpr hi.le),if_pos hi]
  linarith only [hh,hs,h1,h2]

lemma equal_bound (safe : Safe (k^2) k f) (hj : 4*(j+1) ≤ k+1)
    (hr : k^2 ≤ (k-j)*(k+e j)) :
    align k j j f ≤ k*share k e j j f := by
  have hh := opposite safe le_rfl hj hr
  have hs := test_diag safe (by omega) (by omega : j ≤ k)
  have hv := var_pos safe.sign k j
  have h1 := mul_le_mul_of_nonneg_right (show (height k j:ℤ) ≤ k by unfold height; omega)
    (show (0:ℤ) ≤ (1+2*rim j+2*e j)*variance k j f by positivity)
  have h2 : ((k:ℤ)-1)*height k j ≤ (k:ℤ)*(k-1-2*(j:ℤ)) := by
    exact mul_le_mul_of_nonneg_right (by omega : (k:ℤ)-1 ≤ k)
      (Nat.cast_nonneg (α:=ℤ) (height k j)) |>.trans_eq (by rw [height_int (by omega)])
  rw [align,sum_add_distrib]
  simp only [share,rate,lt_self_iff_false,if_false,if_true]
  simp only [sq] at hs
  linarith only [hh,hs,h1,mul_le_mul_of_nonneg_right h2 hv]

lemma align_bound (safe : Safe (k^2) k f) (hm : 4*M ≤ k+1)
    (hr : ∀ i<M, k^2 ≤ (k-i)*(k+e i)) (hi : i<M) (hj : j<M) :
    align k i j f ≤ k*share k e i j f := by
  rcases lt_trichotomy i j with h|h|h
  · exact different safe h (by omega) (hr i hi)
  · subst i; exact equal_bound safe (by omega) (hr j hj)
  · rw [swap (by omega)]
    have he : share k e i j f = share k e j i f := by
      simp only [share,if_neg h.ne,if_neg (Ne.symm h.ne)]
      ring
    rw [he]
    exact different safe h (by omega) (hr j hj)

end Erdos176.Mirror
