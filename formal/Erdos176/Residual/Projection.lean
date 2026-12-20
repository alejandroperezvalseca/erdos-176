import Erdos176.Residual.Norm
import Erdos176.Residual.Cross
import Erdos176.Interior.Compare

/-!
Project the residual on the sum of centered tests. The only overlap
charged against test j comes from the j-th uncentered slot.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {u : ℕ → ℤ} {A z : ℤ}

lemma sweep_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hm : j+L ≤ k) (hu : ∀ i, 0 ≤ u i) :
    (∑ P ∈ field k, test k j f P * sweep k L u f P) ≤
      ((k:ℤ)-1)*u j*variance k j f := by
  have he (P : ℤ × ℤ) (i : ℕ) :
      test k j f P * (u i * pair k i f P) = u i * (test k j f P * pair k i f P) := by ring
  simp only [sweep,mul_sum,he]
  rw [sum_comm]
  have hs (i : ℕ) (hi : i ∈ range L) :
      (∑ P ∈ field k, u i * (test k j f P * pair k i f P)) ≤
      if i=j then ((k:ℤ)-1)*u j*variance k j f else 0 := by
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left
      (test_pair safe hk (i:=i) (j:=j) (by have := mem_range.mp hi;omega)) (hu i)) ?_
    split_ifs with h
    · subst i; exact le_of_eq (by ring)
    · rw [mul_zero]
  refine le_trans (sum_le_sum hs) ?_
  simp only [sum_ite_eq',mem_range]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by omega) (hu j)) (var_pos safe.sign _ _)

def gain (k : ℕ) (u : ℕ → ℤ) (A z : ℤ) (j : ℕ) :=
  A * (3*(k:ℤ)+z-28*j) - 4*(k-1:ℤ)*u j

lemma correlation (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hm : 2*M ≤ k+1)
    (hlm : L+M ≤ k+1) (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ A)
    (hz : 22*(k:ℤ)*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z)) :
    (∑ j ∈ range M, gain k u A z j * variance k j f) ≤
      4*∑ P ∈ field k, proj k M f P * resid k L u A f P := by
  simp only [proj,sum_mul]
  rw [sum_comm (s:=field k),mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  have h1 := mul_le_mul_of_nonneg_left
    (test_floor safe hk (by omega : j ≤ k) (Interior.slot_bounds hm hz hx j hj)) ha
  have h2 := sweep_cross safe hk (by omega : j+L ≤ k) hu
  have he (P : ℤ × ℤ) : test k j f P * resid k L u A f P =
      2*A*(test k j f P * zsum k f P)-test k j f P * sweep k L u f P := by
    unfold resid;ring
  simp only [he,sum_sub_distrib,← mul_sum,gain]
  linarith only [h1,h2]

def price (k : ℕ) (u : ℕ → ℤ) (A z : ℤ) (j : ℕ) :=
  (9*(k:ℤ)+6*z-168*j)*A - 24*(k-1:ℤ)*u j

def expense (k L : ℕ) (u : ℕ → ℤ) (A : ℤ) :=
  ((k:ℤ)-1)*mass L u+4*overlap L u+16*A*delay L u

theorem project (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hm : 2*M ≤ k+1) (hl : 2*L ≤ k+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A) (ha' : 0 ≤ A)
    (hz : 22*(k:ℤ)*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z)) :
    A*(∑ j ∈ range M, price k u A z j * variance k j f) ≤
      32*(k:ℤ)^3*expense k L u A := by
  have hs : ((k:ℤ)-1)^2 ≤ (k:ℤ)^2 := by linarith
  have hn : 0 ≤ weight k M f := sum_nonneg (fun _ _ => var_pos safe.sign _ _)
  have he := (proj_sq safe hk hm).trans (mul_le_mul_of_nonneg_right hs hn)
  have hc := correlation safe hk hm (L:=L) (by omega) hu ha' hz hx
  have hb := norm_bound safe hk hl hu ha ha'
  have hsq (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ 16*(k:ℤ)^2*resid k L u A f P^2 + 9*A^2*proj k M f P^2 -
      24*k*A*(proj k M f P * resid k L u A f P) := by
    linarith only [sq_nonneg (4*k*resid k L u A f P-3*A*proj k M f P)]
  have h0 := sum_nonneg hsq
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h0
  have hi (j : ℕ) : price k u A z j * variance k j f =
      6*(gain k u A z j * variance k j f)-9*k*A*variance k j f := by
    unfold price gain;ring
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
  simp only [hi,sum_sub_distrib,← mul_sum,expense]
  unfold weight at he
  linarith only [h0,mul_le_mul_of_nonneg_left he (sq_nonneg A),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℤ)*A by positivity),
    mul_le_mul_of_nonneg_left hb (sq_nonneg (k:ℤ))]

end Erdos176.Residual
