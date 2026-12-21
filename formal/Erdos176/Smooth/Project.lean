import Erdos176.Smooth.Signal

/-! Projection of the smoothed window onto a weighted sum of tests and their reversals. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {u v w : ℕ → ℤ} {A B C D : ℤ}

lemma projected (safe : Safe (k^2) k f) (hk : 3 ≤ k) (hm : 2*M ≤ k) (hl : 2*L≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A)
    (hv : ∀ i, 0 ≤ v i) (hz : v 0=0) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : ∀ j<M, 0<j → w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f))
    (cost : ℕ → ℤ)
    (ht : (∑ P ∈ field k, Mirror.both k M v f P ^2) ≤
      2*k*∑ j ∈ range M, cost j*variance k j f) :
    6*C*D*A^2*((k:ℤ)-1)^2*
      (∑ j ∈ range M, ((B*v j*(3*w j-88)-12*cost j)*variance k j f-B*v j*drop k j)) ≤
    B^2*k*allowance k L u A C D (variance k 0 f) (energy k f) := by
  let T := Mirror.both k M v f
  let H := probe k L u A f
  let q := (k:ℤ)-1
  have ha' : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have hq : 0 ≤ q := by unfold q;omega
  have h1 := weighted safe (by omega) hm hu ha hv hz hw
  have h2 := norm_bound safe hk hl hu ha hc hd
  have hs (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ B^2*(k:ℤ)^2*(H P*H P) + 36*A^2*q^2*T P^2 - 12*A*q*B*k*(T P*H P) := by
    linarith only [sq_nonneg (B*k*H P-6*A*q*T P)]
  have h0 := sum_nonneg hs
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h0
  have he (j : ℕ) :
      (B*v j*(3*w j-88)-12*cost j)*variance k j f-B*v j*drop k j =
        B*(v j*dot k j w f)-12*(cost j*variance k j f) := by
    unfold dot;ring
  simp only [he,sum_sub_distrib,← mul_sum]
  have ha0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg hc hd)
  have ha1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*D*A*q*B*k by positivity)
  have ha2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (B*(k:ℤ)))
  have ha3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ C*D*A^2*q^2 by positivity)
  simp only [bracket,H,T,q] at ha0 ha1 ha2 ha3
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < k by omega)
  linarith only [ha0,ha1,ha2,ha3]

end Erdos176.Smooth
