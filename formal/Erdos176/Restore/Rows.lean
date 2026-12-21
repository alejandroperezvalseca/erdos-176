import Erdos176.Center.Products
import Erdos176.Smooth.Deletion

/-! The initial correlation at a site is at most the number of nonzero steps. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma read_ceiling (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : core k 0 x) :
    Center.count k f x ≤ (k:ℤ)-1 := by
  let F (i : ℕ) (d : ℤ) := atIdx f x*atIdx f (x+i*d)
  have he (i : ℕ) (hi : i ∈ range k) : ∑ d ∈ used k x, F (i+1) d ≤ 0 := by
    have hu := mem_range.mp hi
    have hh := abs_le.mp (row_balance safe hk hx (Nat.zero_le k)
      (by omega : -(0:ℤ) ≤ ((i+1:ℕ):ℤ)) (by omega) (by omega))
    unfold F
    rw [← mul_sum,sum_used hk (core_in hx),mul_zero,add_zero]
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> linarith only [hh]
  have hi : ∑ d ∈ used k x, F 0 d = (k:ℤ)-1 := by
    have hh (d : ℤ) : F 0 d=1 := by
      simp only [F,Nat.cast_zero,zero_mul,add_zero]
      rcases at_sign safe.sign x with h|h <;> rw [h] <;> decide
    simp only [hh,sum_const,nsmul_eq_mul,card_used hk (core_in hx),mul_one]
  rw [count_eq hk (core_in hx),readings]
  simp only [window,Nat.cast_zero,zero_mul,sub_zero,mul_sum]
  change (∑ d ∈ used k x, ∑ i ∈ range (k+1), F i d) ≤ _
  rw [sum_comm,sum_range_succ',hi]
  exact add_le_of_nonpos_left (sum_nonpos he)

lemma embed (k j b r : ℕ) : Center.cell k j b r = Center.cell k 0 b (j+r) := by
  simp [Center.cell]

lemma full_cell (hb : b<k+1) (hr : r<height k j) :
    j+r<height k 0 ∧ core k 0 (Center.cell k j b r) := by
  have hh : j+r<height k 0 := by unfold height at *;omega
  exact ⟨hh,by rw [embed];exact cell_core hb hh⟩

lemma restore_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hj : 2*j<k) (hb : b<k+1) :
    spread k 0 f b-4*(j:ℤ)*((k:ℤ)-1) ≤
      2*∑ r ∈ range (height k j), Center.count k f (Center.cell k j b r) := by
  let F (r : ℕ) := (k:ℤ)-1-Center.count k f (Center.cell k 0 b r)
  have hi : Set.InjOn (fun r => j+r) (↑(range (height k j)) : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_left_cancel h
  have hs : (range (height k j)).image (fun r => j+r) ⊆ range (height k 0) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (full_cell hb (mem_range.mp hr)).1
  have he := sum_le_sum_of_subset_of_nonneg (f:=F) hs (fun r hr _ =>
    sub_nonneg.mpr (read_ceiling safe hk (cell_core hb (mem_range.mp hr))))
  rw [sum_image hi] at he
  simp only [F,← embed k j b,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,height_int hj,
    height_int (by omega : 2*0<k),Nat.cast_zero] at he
  linarith only [he,pair_total safe hk 0 hb]

end Erdos176.Restore
