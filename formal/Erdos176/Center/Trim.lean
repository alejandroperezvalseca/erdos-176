import Erdos176.Center.Squares
import Erdos176.Center.Moving

/-! Deleting one row from each end costs at most eight times the size of the square. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {j b : ℕ}

lemma shorten (hj : 2*(j+1) < k) (f : ℕ → ℤ) (b : ℕ) :
    column k j f b=atIdx f (cell k j b 0)+column k (j+1) f b+
      atIdx f (cell k j b (height k (j+1)+1)) := by
  have he : height k j=height k (j+1)+1+1 := by unfold height;omega
  have hh (r : ℕ) : cell k j b (r+1)=cell k (j+1) b r := by
    unfold cell
    push_cast
    ring
  unfold column
  rw [he,sum_range_succ,sum_range_succ']
  simp_rw [hh]
  ring

lemma one_loss (hs : Period.Signs f) (hj : 2*(j+1) < k) (b : ℕ) :
    spread k j f b-spread k (j+1) f b ≤ 8*((k:ℤ)-1) := by
  have hd : |column k (j+1) f b-column k j f b| ≤ 2 := by
    rw [shorten hj f b]
    rcases at_sign hs (cell k j b 0) with h|h <;>
      rcases at_sign hs (cell k j b (height k (j+1)+1)) with g|g <;>
      rw [h,g,abs_le] <;> omega
  have hh : |column k (j+1) f b+column k j f b| ≤ 2*((k:ℤ)-1) := by
    have hu := abs_le.mp (column_bound hs k (j+1) b)
    have hv := abs_le.mp (column_bound hs k j b)
    rw [abs_le]
    unfold height at hu hv
    omega
  have h := mul_le_mul hd hh (abs_nonneg _) (by decide)
  rw [← abs_mul,abs_le] at h
  rw [spread,spread,height_int (by omega : 2*j<k),height_int hj]
  push_cast
  linarith only [h.2,Nat.cast_nonneg (α:=ℤ) j]

lemma trim (hs : Period.Signs f) (hj : 2*j < k) :
    variance k 0 f-8*j*(k:ℤ)^2 ≤ variance k j f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := sum_le_sum (s:=range (k+1)) (fun b _ => one_loss hs hj b)
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
    unfold variance at *
    push_cast at hh ⊢
    linarith only [hh,ih (by omega)]

end Erdos176.Center
