import Erdos176.Stability.Loss

/-! Choose an integer parameter and count the residue classes extended to k terms. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

/-- An integer value m at least 5√k is enough for the final estimate. -/
theorem budget_upper (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (m : ℕ) (h1 : 25*k ≤ m^2) (h2 : m ≤ 5*k) :
    15*budget k f ≤ 14*(m:ℤ)*k^2 := by
  let L := (m-1)/10+1
  have hm : 1 ≤ m := by by_contra hb; rw [show m=0 by omega] at h1; norm_num at h1; omega
  have hL : 0 < L := by unfold L; omega
  have hL1 : 2*L ≤ k+1 := by unfold L; omega
  have hL2 : 10*((L:ℤ)-1) ≤ m := by unfold L; omega
  have hL3 : (m:ℤ) ≤ 10*L := by unfold L; omega
  have hL4 : 25*(k:ℤ) ≤ (m:ℤ)^2 := by exact_mod_cast h1
  have h0 := stability safe hk L hL hL1
  have h3 : 5*(16*(L:ℤ)*(L-1)+3*(k-1:ℤ)) ≤ 14*L*(m:ℤ) := by
    linarith only [mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg (α:=ℤ) L),
      mul_le_mul_of_nonneg_left hL3 (Nat.cast_nonneg (α:=ℤ) m),hL4]
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<L by omega)
  linarith only [h0,mul_le_mul_of_nonneg_left h3 (sq_nonneg (k:ℤ))]

lemma loss_estimate (safe : Safe (k^2) k f) (hk : 1 ≤ k) (ho : k%2=1)
    (m : ℕ) (h1 : 25*k ≤ m^2) (h2 : m ≤ 5*k) :
    15*(∑ i ∈ range (k+1), loss k f i) ≤ 28*(m:ℤ)*k^2 := by
  linarith only [loss_total safe.sign hk ho,budget_upper safe hk m h1 h2]

lemma subword (safe : Safe n k f) (m : ℕ) (hm : m ≤ n) : Safe m k f :=
  ⟨safe.sign,fun a d hd he => safe.small a d hd (lt_of_lt_of_le he hm)⟩

lemma loss_at (i : ℕ) (b : ℤ)
    (hb : |ap (k-1) f i (k+1)| ≤ b) :
    ((k:ℤ)-1)^2-b^2 ≤ loss k f i := by
  have h := abs_le.mp hb
  unfold loss
  linarith only [mul_nonneg (show 0 ≤ b+ap (k-1) f i (k+1) by omega)
    (show 0 ≤ b-ap (k-1) f i (k+1) by omega)]

lemma extra_columns (t : ℕ) (safe : Safe (k^2+t) k f) (hk : 1 ≤ k) (ho : k%2=1)
    (ht : t < k/2) :
    2*((t:ℤ)+1)*(((k:ℤ)-1)^2-10) ≤ ∑ i ∈ range (k+1), loss k f i := by
  let h := (k+1)/2
  have hp : k+1=2*h := by unfold h; omega
  have hh : 0<h := by omega
  have hh' : k+1=h+h := by omega
  have hx (a : ℕ) (ha : a ∈ range (t+1)) :
      2*(((k:ℤ)-1)^2-10) ≤ loss k f a + loss k f (h+a) := by
    rw [mem_range] at ha
    have hh1 : a+(k-1)*(k+1)<k^2+t := by
      have := width_square hk
      omega
    have hs := abs_le.mp (safe.small a (k+1) (by omega) hh1)
    have hcut : |ap (k-1) f a (k+1)| ≤ 2 := by
      have e := ap_succ (k-1) a (k+1) f
      rw [Nat.sub_add_cancel hk] at e
      rw [abs_le]
      rcases safe.sign (a+(k-1)*(k+1)) with g|g <;> omega
    have hp' : |ap (k-1) f (h+a) (k+1)| ≤ 4 := by
      rw [hp] at hh1 ⊢
      rw [add_comm h a]
      exact paired safe hk a h hh hh1
    linarith only [loss_at _ _ hcut,loss_at _ _ hp']
  have h1 := sum_le_sum hx
  rw [sum_const,card_range,nsmul_eq_mul] at h1
  have h2 : (∑ i ∈ range (t+1), (loss k f i+loss k f (h+i))) ≤
      ∑ i ∈ range h, (loss k f i+loss k f (h+i)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ =>
      add_nonneg (loss_nonneg safe.sign hk _) (loss_nonneg safe.sign hk _))
  rw [hh',sum_range_add,← sum_add_distrib]
  push_cast at h1
  linarith only [h1,h2]

end Erdos176.Stability
