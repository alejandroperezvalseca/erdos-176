import Erdos176.Center.Products

/-! A sum of centered tests has controlled squared norm and is correlated with the window sum. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j L : ℕ} {w : ℤ}

def proj (k L : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) := ∑ j ∈ range L, test k j f P
def weight (k L : ℕ) (f : ℕ → ℤ) := ∑ j ∈ range L, variance k j f

lemma proj_cross (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : j≤k) :
    (∑ P ∈ field k, test k j f P * proj k j f P) ≤
    j*((k:ℤ)-1)*variance k j f := by
  simp only [proj,mul_sum]
  rw [sum_comm]
  have h (i : ℕ) (hi : i ∈ range j) :
      (∑ P ∈ field k, test k j f P * test k i f P) ≤ ((k:ℤ)-1)*variance k j f := by
    refine le_trans (test_cross safe hk hj (mem_range.mp hi)) ?_
    exact mul_le_mul_of_nonneg_right (by unfold height;omega) (var_pos safe.sign k j)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_assoc] using sum_le_sum h

lemma proj_succ (k L : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :
    proj k (L+1) f P^2 = proj k L f P^2 + test k L f P^2 +
      2*(test k L f P*proj k L f P) := by
  rw [proj,sum_range_succ,← proj]
  ring

lemma proj_sq (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L≤k+1) :
    (∑ P ∈ field k, proj k L f P^2) ≤ ((k:ℤ)-1)^2*weight k L f := by
  induction L with
  | zero => simp [weight,proj]
  | succ L ih =>
    simp only [proj_succ,sum_add_distrib,← mul_sum]
    rw [test_diag safe hk (by omega : L≤k),height_int (by omega : 2*L<k)]
    have he : weight k (L+1) f=weight k L f+variance k L f := sum_range_succ _ _
    rw [he]
    linarith only [ih (by omega),proj_cross safe hk (by omega : L≤k)]

lemma proj_floor (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L≤k+1)
    (hw : ∀ j<L, (8*((k:ℤ)+1)+(w+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    w*weight k L f ≤ 8*∑ P ∈ field k, proj k L f P*zsum k f P := by
  have hh := sum_le_sum (s:=range L) (fun j hj =>
    test_floor safe hk (by have := mem_range.mp hj;omega) (hw j (mem_range.mp hj)))
  simp only [← mul_sum] at hh
  simp only [weight,proj,sum_mul]
  rw [sum_comm (s:=field k)]
  exact hh

lemma project (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hl : 2*L≤k+1)
    (hw : ∀ j<L, (8*((k:ℤ)+1)+(3*(k:ℤ)+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j) :
    9*weight k L f ≤ 128*budget k f := by
  have hs : ((k:ℤ)-1)^2 ≤ (k:ℤ)^2 := by linarith
  have hn : 0 ≤ weight k L f := sum_nonneg (fun _ _ => var_pos safe.sign _ _)
  have he := (proj_sq safe hk hl).trans (mul_le_mul_of_nonneg_right hs hn)
  have hh := mul_le_mul_of_nonneg_left (proj_floor safe hk hl hw) (Nat.cast_nonneg (α:=ℤ) k)
  have hsq (P : ℤ × ℤ) (_ : P ∈ field k) :
      0 ≤ 64*(k:ℤ)^2*zsum k f P^2+9*proj k L f P^2-48*k*(proj k L f P*zsum k f P) := by
    linarith only [sq_nonneg (8*k*zsum k f P-3*proj k L f P)]
  have hu := sum_nonneg hsq
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,energy hk] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<(k:ℤ)^2 by positivity)
  linarith only [hu,hh,he]

end Erdos176.Center
