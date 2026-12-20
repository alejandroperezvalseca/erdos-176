import Erdos176.Stability.Drift

/-! Bound the sum over pairs of slots near opposite ends. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma triangle_zero (L : ℕ) :
    2*(∑ i ∈ range L, (i:ℤ))=(L:ℤ)*(L-1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

lemma min_sum (L : ℕ) :
    3*(∑ i ∈ range L, ∑ j ∈ range L, ((min i j : ℕ):ℤ)) ≤ (L:ℤ)^2*(L-1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 (i) (hi : i ∈ range L) : ((min i L : ℕ):ℤ)=(i:ℤ) := by
      rw [min_eq_left (mem_range.mp hi).le]
    have h2 (i) (hi : i ∈ range L) : ((min L i : ℕ):ℤ)=(i:ℤ) := by
      rw [min_eq_right (mem_range.mp hi).le]
    simp only [sum_range_succ,min_self,sum_add_distrib]
    rw [sum_congr rfl h1,sum_congr rfl h2,Nat.cast_succ]
    linarith only [ih, triangle_zero L, Nat.cast_nonneg (α:=ℤ) L]

lemma cross_twin (safe : Safe (k^2) k f) (i j : ℕ) (h : i+j<k) :
    twin k f i (k-j) ≤ 2*(k:ℤ)^2*(min i j : ℕ) := by
  rcases le_total i j with hi|hj
  · rw [min_eq_left hi]
    exact twin_off safe _ _ (by omega) (by omega)
  · rw [min_eq_right hj,twin_symm]
    have he := shift_eq k j (k-i) (by omega) (by omega) f
    rw [Nat.sub_sub_self (by omega : i ≤ k)] at he
    rw [he]
    exact twin_off safe _ _ (by omega) (by omega)

lemma near_twin (safe : Safe (k^2) k f) (i j : ℕ) (h : i+j<k) :
    twin k f i j ≤ (if i=j then (k:ℤ)^2*(k-1) else 0)+2*(k:ℤ)^2*(min i j : ℕ) := by
  rcases lt_trichotomy i j with hi|hi|hi
  · rw [if_neg hi.ne,zero_add,min_eq_left hi.le]
    exact twin_off safe i j hi (by omega)
  · subst j
    rw [if_pos rfl,twin_diag safe.sign _ _ (by omega)]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg (Ne.symm hi.ne),zero_add,min_eq_right hi.le,twin_symm]
    exact twin_off safe j i hi (by omega)

def matrixSum (k : ℕ) (f : ℕ → ℤ) (L : ℕ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, (twin k f i j + twin k f i (k-j))

lemma matrix_upper (safe : Safe (k^2) k f) (L : ℕ) (hl : 2*L ≤ k+1) :
    3*matrixSum k f L ≤ 3*(L:ℤ)*k^2*((k:ℤ)-1)+4*(k:ℤ)^2*L^2*(L-1) := by
  have hh (i : ℕ) (hi : i ∈ range L) (j : ℕ) (hj : j ∈ range L) :
      twin k f i j + twin k f i (k-j) ≤
      (if i=j then (k:ℤ)^2*(k-1) else 0)+4*(k:ℤ)^2*(min i j : ℕ) := by
    rw [mem_range] at hi hj
    linarith only [near_twin safe i j (by omega), cross_twin safe i j (by omega)]
  have he (i : ℕ) (hi : i ∈ range L) :
      (∑ j ∈ range L, if i=j then (k:ℤ)^2*(k-1) else 0) = (k:ℤ)^2*(k-1) := by
    simp [hi]
  have h := sum_le_sum (s:=range L) (fun i hi => sum_le_sum (s:=range L) (hh i hi))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_congr rfl he, sum_const,card_range,nsmul_eq_mul] at h
  have hmin := mul_le_mul_of_nonneg_left (min_sum L) (sq_nonneg (k:ℤ))
  simp only [matrixSum,sum_add_distrib]
  linarith only [h,hmin]

lemma drift_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (L : ℕ) (hl : 2*L ≤ k+1) :
    (L:ℤ)*budget k f - 2*k^2*L*(L-1:ℤ) ≤ ∑ i ∈ range L, drift k f i := by
  have h := sum_le_sum (s:=range L) (fun i hi =>
    drift_lower safe hk i (by have := mem_range.mp hi; omega))
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at h
  linarith only [h, congrArg (fun z : ℤ => z*(k:ℤ)^2) (triangle_zero L)]

end Erdos176.Stability
