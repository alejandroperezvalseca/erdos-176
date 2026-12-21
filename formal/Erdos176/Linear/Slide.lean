import Erdos176.Linear.Blocks

/-! Translate a bounded function by one slot and control an omitted row. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {v : ℤ}

lemma total_mono {F G : ℕ → ℕ → ℤ}
    (hu : ∀ a d, 0<d → d<k → a+k*d<k^2 → F a d ≤ G a d) :
    Stability.total k F ≤ Stability.total k G := by
  refine sum_le_sum fun t ht => sum_le_sum fun a ha => ?_
  have hi := mem_range.mp ht
  have hh := mem_range.mp ha
  have := width_eq (k:=k) (t+1) (by omega)
  exact hu a _ (by omega) (by omega) (by omega)

lemma total_bound (hk : 1 ≤ k) (F : ℕ → ℕ → ℤ) (hv : 0 ≤ v)
    (hu : ∀ a d, F a d ≤ v) : Stability.total k F ≤ (k:ℤ)^3*v := by
  have hh := total_mono (k:=k) (F:=F) (G:=fun _ _ => v*1)
    (fun a d _ _ _ => by rw [mul_one];exact hu a d)
  have he : Stability.total k (fun _ _ => v*1) = v * Stability.total k (fun _ _ => 1) := by
    simp only [Stability.total,mul_sum]
  rw [he] at hh
  have hb : Stability.total k (fun _ _ => 1) ≤ (k:ℤ)^3 := by
    linarith only [total_one k hk,sq_nonneg (k:ℤ),show 0 ≤ (k:ℤ)^3 by positivity]
  rw [mul_comm _ v]
  exact hh.trans (mul_le_mul_of_nonneg_left hb hv)

lemma slide_scaled (hk : 1 ≤ k) (F : ℕ → ℕ → ℤ)
    (hu : ∀ a d, |F a d| ≤ v) :
    |Stability.total k (fun a d => F (a+d) d)-Stability.total k F| ≤ (k:ℤ)*(k-1)*v := by
  have h (w d : ℕ) :
      |(∑ a ∈ range w, F (a+d) d)-∑ a ∈ range w, F a d| ≤ 2*(d:ℤ)*v := by
    have hh := sum_range_add (fun x => F x d) d w
    rw [add_comm d w,sum_range_add] at hh
    simp only [add_comm d _] at hh
    rw [show (∑ a ∈ range w, F (a+d) d)-∑ a ∈ range w, F a d =
          (∑ a ∈ range d, F (w+a) d)-∑ a ∈ range d, F a d by linarith only [hh],
        ← sum_sub_distrib]
    have hx (a : ℕ) (_ : a ∈ range d) : |F (w+a) d-F a d| ≤ v+v :=
      (abs_sub _ _).trans (add_le_add (hu _ _) (hu _ _))
    have hr := le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hx)
    rw [sum_const,card_range,nsmul_eq_mul] at hr
    linarith only [hr]
  unfold Stability.total
  rw [← sum_sub_distrib]
  have hc := sum_le_sum (s:=range (k-1)) fun t _ => h (width k (t+1)) (t+1)
  rw [← sum_mul,← mul_sum,triangle,Nat.cast_sub hk] at hc
  push_cast at hc
  rw [sub_add_cancel,mul_comm _ (k:ℤ)] at hc
  exact (abs_sum_le_sum_abs _ _).trans hc

lemma bad_row (hk : 1 ≤ k) (F : ℕ → ℕ → ℤ) (hv : 0 ≤ v)
    (hg : ∀ a d, 0<d → d<k → a+k*d<size k → F a d=0)
    (hu : ∀ a d, 0<d → d<k → |F a d| ≤ v) :
    |Stability.total k F| ≤ (k:ℤ)^2*v := by
  have h (t : ℕ) (ht : t ∈ range (k-1)) :
      |∑ a ∈ range (width k (t+1)), F a (t+1)| ≤ k*v := by
    have hi := mem_range.mp ht
    have hh := width_eq (k:=k) (t+1) (by omega)
    have hx := size_add hk
    have hw : k ≤ width k (t+1) := by
      unfold width
      exact Nat.le_mul_of_pos_left _ (by omega)
    set u := width k (t+1)-k
    have he : ∑ a ∈ range u, F a (t+1)=0 := by
      refine sum_eq_zero fun a ha => hg _ _ (by omega) (by omega) ?_
      have := mem_range.mp ha
      omega
    rw [show width k (t+1)=u+k by omega,sum_range_add,he,zero_add]
    have hl := sum_le_sum (s:=range k) fun a _ => hu (u+a) (t+1) (by omega) (by omega)
    rw [sum_const,card_range,nsmul_eq_mul] at hl
    exact (abs_sum_le_sum_abs _ _).trans hl
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hk,Nat.cast_one] at he
  unfold Stability.total
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) hv]

end Erdos176.Linear
