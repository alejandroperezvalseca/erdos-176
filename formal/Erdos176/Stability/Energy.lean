import Erdos176.Stability.Norm

/-! Expanding a single square gives the stability estimate for any admissible number of slots. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma total_sum (k m : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    total k (fun a d => ∑ i ∈ range m, g i a d) =
      ∑ i ∈ range m, total k (g i) := by
  unfold total
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

def ends (k : ℕ) (f : ℕ → ℤ) (i a d : ℕ) :=
  slot f i a d + slot f (k-i) a d

def outer (k : ℕ) (f : ℕ → ℤ) (L a d : ℕ) :=
  ∑ i ∈ range L, ends k f i a d

lemma sum_eq_drift (k L : ℕ) (f : ℕ → ℤ) :
    total k (fun a d => ap (k+1) f a d * outer k f L a d) =
      ∑ i ∈ range L, drift k f i := by
  simp only [outer,mul_sum]
  rw [total_sum k L (fun i a d => ap (k+1) f a d * ends k f i a d)]
  apply sum_congr rfl
  intro i _
  simp only [ends,mul_add,total_add,drift,dotZ]

lemma expand_pair (k i j : ℕ) (hj : j ≤ k) (f : ℕ → ℤ) :
    total k (fun a d => ends k f i a d * ends k f j a d) =
    twin k f i j + twin k f i (k-j) := by
  simp only [ends,mul_add,add_mul,total_add,twin,corr,Nat.sub_sub_self hj]
  ring

lemma square_eq_matrix (k L : ℕ) (hl : 2*L ≤ k+1) (f : ℕ → ℤ) :
    total k (fun a d => (outer k f L a d)^2) = matrixSum k f L := by
  simp only [outer,sq,sum_mul]
  simp only [mul_sum]
  rw [total_sum k L (fun i a d =>
    ∑ j ∈ range L, ends k f i a d * ends k f j a d)]
  unfold matrixSum
  apply sum_congr rfl
  intro i _
  rw [total_sum k L (fun j a d => ends k f i a d * ends k f j a d)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  exact expand_pair k i j (by omega) f

lemma square_nonneg (k L : ℕ) (hl : 2*L ≤ k+1) (f : ℕ → ℤ) :
    0 ≤ (L:ℤ)^2 * budget k f -
      2*L*(∑ i ∈ range L, drift k f i)+matrixSum k f L := by
  have hh (a d : ℕ) :
      0 ≤ (L:ℤ)^2 * (ap (k+1) f a d)^2 -
        2*L*(ap (k+1) f a d * outer k f L a d)+(outer k f L a d)^2 := by
    linarith only [sq_nonneg ((L:ℤ)*ap (k+1) f a d - outer k f L a d)]
  rw [← sum_eq_drift,← square_eq_matrix k L hl]
  have h := sum_nonneg (s:=range (k-1)) (fun t _ => sum_nonneg (s:=range (width k (t+1)))
    (fun a _ => hh a (t+1)))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  unfold budget total
  exact h

theorem stability (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (L : ℕ) (hL : 0 < L) (hl : 2*L ≤ k+1) :
    3*(L:ℤ)*budget k f ≤ (k:ℤ)^2*(16*L*(L-1:ℤ)+3*(k-1:ℤ)) := by
  have hpos : (0:ℤ) < L := by omega
  have h0 := square_nonneg k L hl f
  have h1 := mul_le_mul_of_nonneg_left (drift_sum safe hk L hl) hpos.le
  have h2 := matrix_upper safe L hl
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h0,h1,h2]

end Erdos176.Stability
