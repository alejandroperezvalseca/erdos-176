import Erdos176.Smooth.Rows
import Erdos176.Smooth.Combine

/-! For any fixed nonzero step residue the field uses at most k−1 copies of each residue. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def lift (H : Circle k → Circle k → ℤ) (P : ℤ × ℤ) : ℤ := H P.1 P.2

lemma row_mass (hk : 1 ≤ k) (c : ℕ) (hc : c<k)
    (J : Circle k → Circle k → ℤ) (hn : ∀ b d, 0 ≤ J b d) :
    (∑ t ∈ range k, ∑ d ∈ used k (site k c t), J (site k c t) d) ≤
      (∑ d, ∑ b, J b d)-(∑ b, J b 0)-(∑ b, J b (k-c)) := by
  let F (b : Circle k) := (∑ d, J b d)-J b (k-c)-J b 0
  have he (t : ℕ) (ht : t ∈ range k) (b : Circle k) :
      (∑ d ∈ used k (site k c t), J b d) = F b := by
    rw [complete hk (site_in hc (mem_range.mp ht)) (J b),missing,site_div c (mem_range.mp ht),
      Int.cast_natCast]
  rw [sum_congr rfl (fun t ht => he t ht (site k c t)),row_count]
  have hp : 0 ≤ F (k-c) := by
    rw [← he 0 (mem_range.mpr hk)]
    exact sum_nonneg (fun _ _ => hn _ _)
  apply (sub_le_self _ hp).trans
  unfold F
  rw [sum_sub_distrib,sum_sub_distrib,sum_comm]
  exact le_of_eq (by ring)

lemma field_mass (hk : 1 ≤ k) (J : Circle k → Circle k → ℤ) (hn : ∀ b d, 0 ≤ J b d) :
    (∑ P ∈ field k, lift J P) ≤
      ((k:ℤ)-1)*((∑ d, ∑ b, J b d)-(∑ b, J b 0)) := by
  rw [sites k _ hk,rows hk]
  have hu := sum_le_sum (s:=range k) (fun c hc => row_mass hk c (mem_range.mp hc) J hn)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,skip_zero (fun d => ∑ b, J b d)] at hu
  unfold lift
  dsimp only
  exact hu.trans (le_of_eq (by ring))

lemma kernel_mass (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L≤k)
    {u : ℕ → ℤ} {A : ℤ} (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    (∑ P ∈ field k, (lift (kernel L u (V k f)) P)^2) ≤
      ((k:ℤ)-1)*((2*((k:ℤ)+1)*Residual.mass L u-4*A^2)*energy k f+
        16*((k:ℤ)+1)^2*A^2) := by
  let H := kernel L u (V k f)
  have he : (∑ b, H b 0 * H b 0) = 4*A^2*energy k f := by
    unfold H energy
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [kernel_zero L u _ b ha]; ring
  have hf := field_mass (k:=k) (by omega) (fun b d => H b d * H b d)
    (fun b d => mul_self_nonneg _)
  rw [he] at hf
  simp only [lift, sq]
  refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by omega))
  have hh := kernel_estimate safe hk hl hu ha
  unfold bil at hh
  unfold H
  linarith only [hh]

end Erdos176.Smooth
