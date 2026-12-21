import Erdos176.Mirror.Alignment

/-! The squared norm of an arbitrary nonnegative weighted sum of tests
and its reversal. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

def linear (k M : ℕ) (v : ℕ → ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  ∑ j ∈ range M, v j * test k j f P

def both (k M : ℕ) (v : ℕ → ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  linear k M v f P + linear k M v f (flipped k P)

def penalty (M : ℕ) (e : ℕ → ℕ) (v : ℕ → ℤ) (j : ℕ) :=
  2*∑ i ∈ range M, v i * rate e j i

def bill (k M : ℕ) (e : ℕ → ℕ) (v : ℕ → ℤ) (j : ℕ) :=
  v j*(k*v j+penalty M e v j)

variable {v : ℕ → ℤ} {e : ℕ → ℕ}

lemma collect (k M : ℕ) (v : ℕ → ℤ) (e : ℕ → ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range M, ∑ i ∈ range M, v j*v i * share k e i j f) =
    ∑ j ∈ range M, bill k M e v j*variance k j f := by
  let d (j : ℕ) := v j * ((k:ℤ)*v j) * variance k j f
  let a (j i : ℕ) := v j*(v i * rate e j i)*variance k j f
  have he (j i : ℕ) : v j*v i * share k e i j f =
      (if i=j then d j else 0)+a j i+a i j := by
    unfold share d a
    split_ifs with h
    · subst i;ring
    · ring
  simp only [he,sum_add_distrib,sum_ite_eq']
  rw [sum_comm (f:=fun i j => a j i)]
  have hh (j : ℕ) (hj : j ∈ range M) : (if j ∈ range M then d j else 0)=d j :=
    if_pos hj
  rw [sum_congr rfl hh,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [bill,penalty,a,← sum_mul,← mul_sum]
  ring

lemma square (hk : 1 ≤ k) (v : ℕ → ℤ) (M : ℕ) (f : ℕ → ℤ) :
    (∑ P ∈ field k, both k M v f P ^2) =
    2*∑ j ∈ range M, ∑ i ∈ range M, v j*v i * align k i j f := by
  let T := linear k M v f
  have he (P : ℤ × ℤ) : both k M v f P ^2 =
      (T P * both k M v f P) + T (flipped k P) * both k M v f (flipped k P) := by
    unfold both T
    rw [flipped_twice]
    ring
  simp only [he,sum_add_distrib]
  rw [flip_sum hk (fun P => T P*both k M v f P),← two_mul]
  congr 1
  have hb (P : ℤ × ℤ) : both k M v f P =
      ∑ i ∈ range M, v i * (test k i f P+test k i f (flipped k P)) := by
    simp only [both,linear,mul_add,sum_add_distrib]
  rw [show T=linear k M v f by rfl]
  simp only [hb,linear,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=field k)]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [align,mul_sum]
  exact sum_congr rfl (fun P _ => by ring)

lemma bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 4*M ≤ k+1)
    (hr : ∀ i<M, k^2 ≤ (k-i)*(k+e i)) (hv : ∀ i, 0 ≤ v i) :
    (∑ P ∈ field k, both k M v f P ^2) ≤
    2*k*∑ j ∈ range M, bill k M e v j*variance k j f := by
  rw [square hk,← collect,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  simp only [mul_sum]
  refine sum_le_sum (fun j hj => sum_le_sum (fun i hi => ?_))
  have hh := align_bound safe hm hr (mem_range.mp hi) (mem_range.mp hj)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (hv j) (hv i))]

end Erdos176.Mirror
