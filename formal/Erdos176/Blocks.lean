import Erdos176.Windows
namespace Erdos176
open Finset

lemma split_ap (k m a d : ℕ) (f : ℕ → ℤ) :
    ap (k+m) f a d = ap k f a d + ap m f (a+k*d) d := by
  simp only [ap,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  ring

lemma trivial_bound (m a d : ℕ) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    -(m:ℤ) ≤ ap m f a d ∧ ap m f a d ≤ (m:ℤ) := by
  induction m with
  | zero => simp [ap]
  | succ m ih =>
    have he : ap (m+1) f a d = ap m f a d + f (a+m*d) := sum_range_succ _ _
    have hb : -1 ≤ f (a+m*d) ∧ f (a+m*d) ≤ 1 := by
      constructor <;> nlinarith [hf (a+m*d)]
    rw [he]
    omega

lemma join_squares (k m u y : ℤ) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hu : k*u^2 ≤ m^2) (hy : y^2 ≤ k) : k * (y+u)^2 ≤ (k+m)^2 := by
  have hz : y*u ≤ m := by
    have hz' : (y*u)^2 ≤ m^2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hy (sq_nonneg u)).trans hu
    nlinarith
  nlinarith only [hu, mul_le_mul_of_nonneg_left hy hk, mul_le_mul_of_nonneg_left hz hk]

lemma split_blocks (n k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1)
    (hs : Small n k f) (m a : ℕ) (ha : 0 < a) (he : a + m*k < n+k) :
    ∃ u v : ℤ, ap m f a k = u+v ∧ (k:ℤ)*u^2 ≤ (m:ℤ)^2 ∧ v^2 ≤ (k:ℤ)^2 := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases h : m < k
    · refine ⟨0,ap m f a k, by simp, by simp, ?_⟩
      have h' := trivial_bound m a k f hf
      have hm : -(k:ℤ) ≤ ap m f a k ∧ ap m f a k ≤ (k:ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hm.2)]
    · let b := m-k
      have hb : k+b = m := by unfold b; omega
      have hm : a+k*k+b*k < n+k := by
        rw [add_assoc, ← Nat.add_mul, hb]
        exact he
      obtain ⟨u,v,hv,hu,hw⟩ := ih b (by unfold b; omega) (a+k*k) (by omega) hm
      have h1 : (k-1)*k+k = k*k := by
        simpa only [Nat.add_mul,one_mul] using congrArg (· * k) (Nat.sub_add_cancel (show 1 ≤ k from hk))
      have h2 := hs a k ha hk (by omega)
      refine ⟨ap k f a k + u, v, ?_, ?_, hw⟩
      · rw [← hb,split_ap,hv,add_assoc]
      · rw [← hb,Nat.cast_add]
        exact join_squares _ _ _ _ (by omega) (by omega) hu h2

lemma block_bound (n k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1)
    (hs : Small n k f) (x : ℕ × ℕ) (h : wt n k x ≠ 0) :
    (k:ℤ)*square f 0 k x ≤ 2*((x.2:ℤ)+1)^2 + 2*(k:ℤ)^3 := by
  obtain ⟨ha,he⟩ := wt_support h
  obtain ⟨u,v,hv,hu,hw⟩ := split_blocks n k hk f hf hs (x.2+1) x.1 ha
    (by rw [Nat.succ_mul,Nat.mul_comm x.2]; omega)
  have eq : path f 0 k x = ap (x.2+1) f x.1 k := by simp [path,ap]
  rw [square,eq,hv]
  simp only [Nat.cast_add,Nat.cast_one] at hu
  nlinarith only [hu, mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg k),
    mul_nonneg (Int.natCast_nonneg k) (sq_nonneg (u-v))]

end Erdos176
