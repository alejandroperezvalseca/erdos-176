import Erdos176.Linear.Anchor
import Erdos176.Linear.Slide

/-! Norm of the sum of the centered endpoint readings. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma cross_shift (hf : Period.Signs f) (hk : 1 ≤ k) (i j : ℕ) :
    |corr k (e k f) (i+1) (j+1)-corr k (e k f) i j| ≤ 4*(k:ℤ)^4 := by
  have hh := slide_scaled (v:=(2*(k:ℤ))*(2*k)) hk
    (fun a d => slot (e k f) i a d * slot (e k f) j a d) (fun a d => by
      rw [abs_mul]
      exact mul_le_mul (e_abs hf _ _) (e_abs hf _ _) (abs_nonneg _) (by positivity))
  have he (a d u : ℕ) : a+(u+1)*d=a+d+u*d := by ring
  simp only [corr,slot,he]
  refine hh.trans ?_
  linarith only [show 0 ≤ (k:ℤ)^3 by positivity]

lemma cross_off (safe : Safe (size k) k f) (hk : 7 ≤ k)
    (i j : ℕ) (hl : i<j) (hu : j≤k) :
    twin k (e k f) i j ≤ (24+8*(i:ℤ))*k^4 := by
  induction i generalizing j with
  | zero =>
    have he := (abs_le.mp (face_abs safe hk hl hu (by positivity : 0 ≤ 2*(k:ℤ))
      (e_abs safe.sign k))).2
    simp only [face,twin,corr,Nat.sub_zero,Nat.cast_zero] at he ⊢
    linarith only [he]
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have h1 := (abs_le.mp (cross_shift safe.sign (by omega : 1 ≤ k) i j)).2
    have h2 := (abs_le.mp (cross_shift safe.sign (by omega : 1 ≤ k) (k-(i+1)) (k-(j+1)))).1
    rw [show k-(i+1)+1=k-i by omega,show k-(j+1)+1=k-j by omega] at h2
    have ha := ih j (by omega) (by omega)
    unfold twin at ha ⊢
    push_cast
    linarith only [h1,h2,ha]

lemma diag (hf : Period.Signs f) (hk : 1 ≤ k) (i : ℕ) :
    twin k (e k f) i i ≤ 8*(k:ℤ)^5 := by
  have h (u : ℕ) : corr k (e k f) u u ≤ (k:ℤ)^3*((2*k)*(2*k)) := by
    refine total_bound hk _ (by positivity) fun a d => ?_
    have he := abs_le.mp (e_abs hf k (a+u*d))
    unfold slot
    linarith only [mul_nonneg (sub_nonneg.mpr he.2)
      (show 0 ≤ 2*(k:ℤ)+e k f (a+u*d) by omega)]
  unfold twin
  linarith only [h i,h (k-i)]

lemma cell (safe : Safe (size k) k f) (hk : 7 ≤ k)
    (hL : 2*L ≤ k+1) (hi : i<L) (hj : j<L) :
    twin k (e k f) i j + twin k (e k f) i (k-j) ≤
      (if i=j then 8*(k:ℤ)^5 else 0)+64*L*(k:ℤ)^4 := by
  have hh (t u : ℕ) (ht : t<L) (hv : t<u) (hu : u≤k) :
      twin k (e k f) t u ≤ 32*L*(k:ℤ)^4 := by
    have hl : 24+8*(t:ℤ) ≤ 32*L := by omega
    exact (cross_off safe hk t u hv hu).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  have h0 := hh i (k-j) hi (by omega) (by omega)
  rcases lt_trichotomy i j with hu|hu|hu
  · rw [if_neg hu.ne]
    linarith only [h0,hh i j hi hu (by omega)]
  · subst j
    rw [if_pos rfl]
    linarith only [h0,diag safe.sign (by omega : 1 ≤ k) i,show 0 ≤ (L:ℤ)*k^4 by positivity]
  rw [if_neg hu.ne',twin_symm k i j _]
  linarith only [h0,hh j i hj hu (by omega)]

lemma norm_estimate (safe : Safe (size k) k f) (hk : 7 ≤ k)
    (hL : 2*L ≤ k+1) (hM : L^2 ≤ k) :
    matrixSum k (e k f) L ≤ 72*L*(k:ℤ)^5 := by
  have he (i : ℕ) (hi : i ∈ range L) :
      (∑ j ∈ range L, if i=j then 8*(k:ℤ)^5 else 0) = 8*(k:ℤ)^5 := by simp [hi]
  have hx := sum_le_sum (s:=range L) fun i hi => sum_le_sum (s:=range L)
    (fun j hj => cell safe hk hL (mem_range.mp hi) (mem_range.mp hj))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hx
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul] at hx
  have h : (L:ℤ)^2 ≤ k := by exact_mod_cast hM
  simp only [matrixSum,sum_add_distrib]
  linarith only [hx,mul_le_mul_of_nonneg_left h (show 0 ≤ (L:ℤ)*k^4 by positivity)]

end Erdos176.Linear
