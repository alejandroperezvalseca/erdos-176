import Erdos176.Windows
namespace Erdos176
open Finset

lemma backup (n q : ℕ) (D : ℕ × ℕ → ℤ) (hD : ∀ x, 0 ≤ D x) :
    (∑ x ∈ box n, wt n (q+1) x * D (x.1+x.2,x.2)) ≤
      ∑ x ∈ box n, wt n q x * D x := by
  let B (y : ℕ × ℕ) := ((y.1-y.2 : ℕ):ℤ) * ((n-(y.1+q*y.2) : ℕ):ℤ)
  have he : ∀ a d, B (a+d,d) = wt n (q+1) (a,d) := by
    intro a d
    simp only [B,wt,Nat.add_sub_cancel]
    rw [show a+d+q*d=a+(q+1)*d by ring]
  have h : (∑ x ∈ box n, wt n (q+1) x * D (x.1+x.2,x.2)) =
      ∑ y ∈ box n, B y * D y := by
    refine sum_bij_ne_zero (fun x _ _ => (x.1+x.2,x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a,d⟩ _ hv
      have e := wt_support (left_ne_zero_of_mul hv)
      simp only [Nat.succ_mul] at e
      simp only [box,mem_product,mem_range]
      omega
    · rintro ⟨a,d⟩ _ _ ⟨a',d'⟩ _ _ ee
      simp only [Prod.mk.injEq] at ee ⊢
      omega
    · rintro ⟨a,d⟩ hy hv
      simp only [box,mem_product,mem_range] at hy
      have hda : d ≤ a := by
        by_contra hn
        simp [B,show a-d=0 by omega] at hv
      refine ⟨(a-d,d), ?_, ?_, ?_⟩
      · simp only [box,mem_product,mem_range]
        omega
      · simp only [← he,Nat.sub_add_cancel hda]
        exact hv
      · simp [Nat.sub_add_cancel hda]
    · rintro ⟨a,d⟩ _ _
      simp only [he]
  rw [h]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (hD x)
  unfold B wt
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

lemma var_upper (n k t : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (ht : k < (t+1)^2)
    (f : ℕ → ℤ) (hf : ∀ u, f u ^ 2 = 1) (hs : Small n k f) :
    variation n k f ≤ ((t:ℤ)+1)*k*diagonal n := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let D := deficit (q+1) f
  have hD : ∀ x, 0 ≤ D x := deficit_nonneg _ _
  have hs1 : (∑ x ∈ box n, wt n (q+1) x * D x) ≤ ∑ x ∈ box n, wt n q x * D x := by
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right _ (hD x)
    unfold wt
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    rw [Nat.succ_mul]
    omega
  have hh : (q:ℤ) * variation n (q+1) f ≤
      ((t:ℤ)+1) * (2 * ∑ x ∈ box n, wt n q x * D x) := by
    have hu := add_le_add hs1 (backup n q D hD)
    rw [← two_mul] at hu
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by omega))
    rw [variation, ← sum_add_distrib, mul_sum, mul_sum]
    apply sum_le_sum
    rintro ⟨a,d⟩ _
    by_cases hw : wt n (q+1) (a,d) = 0
    · simp [hw]
    obtain ⟨ha,hx⟩ := wt_support hw
    have h := cost n (q+1) t (by omega) ht f hf hs a d ha hx
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
    change (q:ℤ)*(_ * _) ≤ ((t:ℤ)+1)*(_ * D (a,d) + _ * D (a+d,d))
    rw [← mul_add, mul_left_comm, mul_left_comm ((t:ℤ)+1)]
    exact mul_le_mul_of_nonneg_left h (wt_nonneg _ _ _)
  have hd := deficit_sum n q hn (by omega) f hf hs
  have hl := hh.trans (mul_le_mul_of_nonneg_left hd (by omega))
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by omega)
  refine le_trans hl (le_of_eq ?_)
  push_cast
  ring

end Erdos176
