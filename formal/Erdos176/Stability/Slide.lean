import Erdos176.Stability.Endpoints

/-! Shifting a range of starts by d costs at most d terms at each end. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma unit_product (h : Period.Signs f) (a b : ℕ) : |f a * f b| ≤ 1 := by
  rcases h a with ha|ha <;> rcases h b with hb|hb <;>
    rw [ha,hb] <;> norm_num

lemma strip (F : ℕ → ℤ) (w d : ℕ)
    (hu : ∀ a, a < w+d → |F a| ≤ 1) :
    |(∑ a ∈ range w, F (a+d)) - ∑ a ∈ range w, F a| ≤ 2*(d:ℤ) := by
  have he : (∑ a ∈ range w, F (a+d)) - ∑ a ∈ range w, F a =
      (∑ a ∈ range d, F (w+a)) - ∑ a ∈ range d, F a := by
    have hh := sum_range_add F d w
    rw [add_comm d w, sum_range_add] at hh
    simp only [add_comm d _] at hh
    linarith
  have h1 (a : ℕ) (ha : a ∈ range d) : |F (w+a)-F a| ≤ 2 := by
    rw [mem_range] at ha
    have := abs_le.mp (hu (w+a) (by omega))
    have := abs_le.mp (hu a (by omega))
    rw [abs_le]
    omega
  rw [he,← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ range d, |F (w+a)-F a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range d, (2:ℤ) := sum_le_sum h1
    _ = _ := by simp [mul_comm]

lemma slide (hk : 1 ≤ k) (F : ℕ → ℕ → ℤ)
    (hu : ∀ a d, 0 < d → d < k → a+(k-1)*d < k^2 → |F a d| ≤ 1) :
    |total k (fun a d => F (a+d) d) - total k F| ≤ (k:ℤ)*(k-1) := by
  unfold total
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he : (∑ t ∈ range (k-1), 2*((t+1:ℕ):ℤ)) = (k:ℤ)*(k-1) := by
    rw [← mul_sum, triangle,Nat.cast_sub hk]
    push_cast
    ring
  rw [← he]
  apply sum_le_sum
  intro t ht
  rw [mem_range] at ht
  apply strip (fun a => F a (t+1))
  intro a ha
  have hh := width_eq (k:=k) (t+1) (by omega)
  have he1 : (k-1)*(t+1)+(t+1)=k*(t+1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  exact hu a _ (by omega) (by omega) (by omega)

lemma corr_slide (safe : Safe (k^2) k f) (hk : 1 ≤ k) (i j : ℕ) :
    |corr k f (i+1) (j+1) - corr k f i j| ≤ (k:ℤ)*(k-1) := by
  have h := slide hk (fun a d => slot f i a d * slot f j a d)
    (fun _ _ _ _ _ => unit_product safe.sign _ _)
  have he (a d u : ℕ) : a+(u+1)*d=a+d+u*d := by ring
  simpa only [corr, slot, he] using h

lemma twin_slide (safe : Safe (k^2) k f) (i j : ℕ) (hi : i<k) (hj : j<k) :
    twin k f (i+1) (j+1) ≤ twin k f i j + 2*(k:ℤ)^2 := by
  have h1 := (abs_le.mp (corr_slide safe (by omega) i j)).2
  have h2 := (abs_le.mp (corr_slide safe (by omega) (k-(i+1)) (k-(j+1)))).1
  rw [show k-(i+1)+1=k-i by omega,show k-(j+1)+1=k-j by omega] at h2
  unfold twin
  linarith

lemma twin_off (safe : Safe (k^2) k f) (i j : ℕ) (hij : i<j) (hj : j ≤ k) :
    twin k f i j ≤ 2*(k:ℤ)^2*i := by
  induction i generalizing j with
  | zero =>
    simpa using (anchor safe j hij hj).2
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have h := twin_slide safe i j (by omega) (by omega)
    push_cast
    linarith only [h, ih j (by omega) (by omega)]

end Erdos176.Stability
