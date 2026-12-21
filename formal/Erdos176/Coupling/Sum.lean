import Erdos176.Restore.Parameters
import Erdos176.Stability.Energy

/-! The sum of all initial readings is exactly the undirected energy. -/
namespace Erdos176.Coupling
open Finset Four Stability Cycle Center Smooth
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma parity (hs : Period.Signs f) (ho : k%2=1) (P : ℤ × ℤ) :
    zsum k f P % 2 = 0 := by
  let X (i : ℕ) := atIdx f (P.1+i*P.2)
  have he (i : ℕ) : X i = 1+2*(X i / 2) := by
    have hg : X i=1 ∨ X i= -1 := hs _
    omega
  have hh : zsum k f P = ∑ i ∈ range (k+1), (1+2*(X i / 2)) := by
    change (∑ i ∈ range (k+1), X i) = _
    exact sum_congr rfl fun i _ => he i
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  omega

lemma z_identity (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1)
    {P : ℤ × ℤ} (hP : P ∈ field k) :
    2*(atIdx f P.1*zsum k f P) = zsum k f P ^ 2 := by
  have hs := parity safe.sign ho P
  have hh := abs_le.mp (mid_small safe hk hP)
  unfold mid at hh
  rcases at_sign safe.sign P.1 with h|h <;> rw [h] at hh ⊢
  · have he : zsum k f P=0 ∨ zsum k f P=2 := by omega
    rcases he with e|e <;> rw [e] <;> decide
  · have he : zsum k f P=0 ∨ zsum k f P= -2 := by omega
    rcases he with e|e <;> rw [e] <;> decide

lemma sum_counts (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1) :
    (∑ x ∈ Smooth.square k, Center.count k f x) = budget k f := by
  have he := sum_congr (s₁:=field k) rfl (fun _ hP => z_identity safe hk ho hP)
  rw [Center.energy hk,← mul_sum,sites k _ hk] at he
  have hh (x : ℤ) (hx : x ∈ Smooth.square k) :
      Center.count k f x = ∑ d ∈ used k x, atIdx f x*zsum k f (x,d) := by
    rw [count_eq hk (mem_Ico.mp hx : inside k x),← mul_sum]
    simp only [readings,zsum,Nat.cast_zero,zero_mul,sub_zero]
  rw [sum_congr rfl hh]
  linarith only [he]

lemma counts_le (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1) (j : ℕ) :
    (∑ x ∈ strip k j, Center.count k f x) ≤ budget k f := by
  rw [← sum_counts safe hk ho]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun x hx _ => sum_nonneg fun _ hd => gain_nonneg safe hk (mem_Ico.mp hx) hd

lemma probe_value (hk : 1 ≤ k) (hj : j ≤ k) (f : ℕ → ℤ) :
    bracket k (test k j f) (zsum k f) =
      ∑ x ∈ strip k j, contrast k j f x * readings k j f x := by
  rw [read_by_site hk hj]
  simp only [readings,ray,zsum,← mul_sum]

lemma total_weight (k j : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ strip k j, magnitude k j f x) = variance k j f := by
  rw [Smooth.strip,cells,variance]
  exact sum_congr rfl fun _ hb => mag_sum _ _ (mem_range.mp hb)

end Erdos176.Coupling
