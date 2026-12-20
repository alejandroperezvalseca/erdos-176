import Erdos176.Four.Base

/-! Sum the four-sign inequality, retaining the two strips at the left edge. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 600000

lemma shift (n : ℕ) (f : ℕ → ℤ) (e : ℤ) (s d : ℕ) :
    (∑ a ∈ range n, pair n f e s d (a+d)) +
      ∑ a ∈ range d, pair n f e s d a = row n f e s d := by
  let F := pair n f e s d
  have he := sum_range_add F d n
  have hh : ∑ a ∈ range (d+n), F a = ∑ a ∈ range n, F a := by
    symm
    apply sum_subset (range_mono (by omega))
    intro a _ ha
    rw [mem_range] at ha
    exact if_neg (by omega)
  rw [hh] at he
  unfold row
  rw [add_comm]
  simpa only [F,add_comm d _] using he.symm

lemma row_fits (n s d : ℕ) :
    (∑ a ∈ range n, fits n s d a) = ((n-s*d:ℕ) : ℤ) := by
  have h : ∑ a ∈ range n, fits n s d a = ∑ a ∈ range (n-s*d), fits n s d a := by
    symm
    apply sum_subset (range_mono (by omega))
    intro a _ ha
    rw [mem_range] at ha
    exact if_neg (by omega)
  rw [h]
  have e (a) (ha : a ∈ range (n-s*d)) : fits n s d a = 1 := by
    rw [mem_range] at ha
    exact if_pos (by omega)
  rw [sum_congr rfl e]
  simp

lemma edge_total (n : ℕ) (f : ℕ → ℤ) (s d : ℕ) :
    (∑ a ∈ range d, pair n f (-1) s d a) + edge n f s d ≤ 2*(d:ℤ) := by
  unfold edge
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ range d, (2:ℤ) := by
      apply sum_le_sum
      intro a _
      unfold pair
      split <;> linarith
    _ = _ := by simp [mul_comm]

lemma row_upper (safe : Safe n k f) (hk : 1 ≤ k) (d : ℕ) (hd : 0 < d) :
    row n f (-1) (k+1) d + row n f (-1) (k-1) d +
      edge n f (k-1) d + edge n f k d ≤ 2*row n f 1 k d + 4*(d:ℤ) := by
  have h := sum_le_sum (s:=range n) (fun a _ => pointwise safe hk a d hd)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,row_fits] at h
  have h1 := shift n f (-1) (k-1) d
  have h2 := shift n f 1 k d
  have h3 := edge_total n f (k-1) d
  have h4 : (((n-k*d:ℕ):ℤ)-((n-(k+1)*d:ℕ):ℤ)) ≤ d := by rw [Nat.succ_mul]; omega
  unfold row edge at *
  linarith only [h,h1,h2,h3,h4]

lemma triangle (p : ℕ) :
    2*(∑ t ∈ range p, ((t+1:ℕ):ℤ)) = (p:ℤ)*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem upper (safe : Safe n k f) (hk : 1 ≤ k) (p : ℕ) :
    tally n f (-1) (k+1) p + tally n f (-1) (k-1) p +
    border n f (k-1) p + border n f k p ≤
    2*tally n f 1 k p + 2*(p:ℤ)*(p+1) := by
  have h := sum_le_sum (s:=range p) (fun t _ => row_upper safe hk (t+1) (by omega))
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold tally border
  linarith only [h,triangle p]

end Erdos176.Four
