import Erdos176.Mirror.Weight
import Erdos176.Residual.Scale

/-! Project the residual onto a weighted sum and its reversal. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000
open Residual
variable {u v : ℕ → ℤ} {e : ℕ → ℕ} {A B z : ℤ}

lemma fixed (hl : 2*L ≤ k+1) (u : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    resid k L u A f (flipped k P) = resid k L u A f P := by
  have he : zsum k f (flipped k P)=zsum k f P := by
    simp only [zsum,flipped,reverse_window]
  rw [resid,resid,he,sweep,sweep]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pair_flip (by have := mem_range.mp hi;omega : i ≤ k)]

lemma weighted (safe : Safe (k^2) k f) (hv : ∀ i, 0 ≤ v i) (hk : 1 ≤ k) (hm : 2*M ≤ k+1)
    (hlm : L+M ≤ k+1) (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ A)
    (hz : 22*(k:ℤ)*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z)) :
    (∑ j ∈ range M, v j*(gain k u A z j * variance k j f)) ≤
      4*∑ P ∈ field k, linear k M v f P * resid k L u A f P := by
  simp only [linear,sum_mul]
  rw [sum_comm (s:=field k),mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  have hw (P : ℤ × ℤ) :
      v j*test k j f P * resid k L u A f P = v j*(test k j f P*resid k L u A f P) := by ring
  simp only [hw,← mul_sum]
  rw [mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ (hv j)
  have h1 := mul_le_mul_of_nonneg_left
    (test_floor safe hk (by omega : j ≤ k) (Interior.slot_bounds hm hz hx j hj)) ha
  have h2 := sweep_cross safe hk (by omega : j+L ≤ k) hu
  have he (P : ℤ × ℤ) : test k j f P * resid k L u A f P =
      2*A*(test k j f P * zsum k f P)-test k j f P * sweep k L u f P := by
    unfold resid;ring
  simp only [he,sum_sub_distrib,← mul_sum,Residual.gain]
  linarith only [h1,h2]

lemma sym_dot (hk : 1 ≤ k) (hl : 2*L ≤ k+1)
    (u v : ℕ → ℤ) (A : ℤ) (f : ℕ → ℤ) :
    (∑ P ∈ field k, both k M v f P * resid k L u A f P) =
    2*∑ P ∈ field k, linear k M v f P * resid k L u A f P := by
  have he := flip_sum hk (fun P => linear k M v f P * resid k L u A f P)
  simp only [fixed hl] at he
  simp only [both,add_mul,sum_add_distrib,he,two_mul]

def score (k M : ℕ) (u v : ℕ → ℤ) (e : ℕ → ℕ) (A B z : ℤ) (j : ℕ) :=
  B*(v j*gain k u A z j) - 4*A*bill k M e v j

theorem project (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hm : 4*M ≤ k+1) (hl : 2*L ≤ k+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A) (ha' : 0 ≤ A)
    (hv : ∀ i, 0 ≤ v i) (hb : 0 ≤ B)
    (hr : ∀ i<M, k^2 ≤ (k-i)*(k+e i))
    (hz : 22*(k:ℤ)*(8+z)+(8+z)^2+128 ≤ 7*(k:ℤ)^2)
    (hx : 144*(M:ℤ)+256 ≤ 8*k+24*(8+z)) :
    A*(∑ j ∈ range M, score k M u v e A B z j * variance k j f) ≤
      B^2*(k:ℤ)^3*expense k L u A := by
  have he := bound safe hk hm hr hv
  have hc := weighted safe hv hk (by omega : 2*M ≤ k+1) (L:=L) (by omega) hu ha' hz hx
  have hd := norm_bound safe hk hl hu ha ha'
  have hsq (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ B^2*(k:ℤ)^2*resid k L u A f P^2 + 4*A^2*both k M v f P^2 -
      4*B*k*A*(both k M v f P * resid k L u A f P) := by
    linarith only [sq_nonneg (B*k*resid k L u A f P-2*A*both k M v f P)]
  have h0 := sum_nonneg hsq
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sym_dot hk hl] at h0
  have hi (j : ℕ) : score k M u v e A B z j * variance k j f =
      B*(v j*(gain k u A z j * variance k j f))-4*A*(bill k M e v j*variance k j f) := by
    unfold score;ring
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
  simp only [hi,sum_sub_distrib,← mul_sum,expense]
  linarith only [h0,mul_le_mul_of_nonneg_left he (sq_nonneg A),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ B*(k:ℤ)*A by positivity),
    mul_le_mul_of_nonneg_left hd (sq_nonneg (B*(k:ℤ)))]

end Erdos176.Mirror
