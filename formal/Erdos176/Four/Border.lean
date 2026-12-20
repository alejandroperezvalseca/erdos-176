import Erdos176.Four.Sum

/-! Equal signs near the left ends save a quadratic number of pairs. -/
namespace Erdos176.Four
open Finset
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 600000

lemma full (safe : Safe n k f) (s a : ℕ) (hs : 0 < s) (ha : a+(k-1)*s<n) :
    (k:ℤ)-1 ≤ ∑ d ∈ range k, pair n f 1 s d a := by
  have he (d : ℕ) (hd : d ∈ range k) : pair n f 1 s d a = 1+f a*f (a+d*s) := by
    have hh := Nat.mul_le_mul_right s (show d ≤ k-1 by rw [mem_range] at hd; omega)
    rw [pair,mul_comm s,if_pos (by omega),one_mul]
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  change _ ≤ (k:ℤ)+f a*ap k f a s
  have h := abs_le.mp (safe.small a s hs ha)
  rcases safe.sign a with h1|h1 <;> rw [h1] <;> linarith

def front (n : ℕ) (f : ℕ → ℤ) (s p a : ℕ) :=
  ∑ t ∈ range p, if a < t+1 then pair n f 1 s (t+1) a else 0

lemma front_nonneg (safe : Safe n k f) (s p a : ℕ) : 0 ≤ front n f s p a := by
  apply sum_nonneg
  intro t _
  split
  · exact (pair_bounds safe.sign _ _ _ _).1
  · exact le_rfl

lemma front_lower (safe : Safe n k f) (s a : ℕ) (hs : 0 < s) (ha : a+(k-1)*s<n) :
    (k:ℤ)-1-2*(a+1) ≤ front n f s (k+1) a := by
  have h0 := full safe s a hs ha
  have h1 : (∑ d ∈ range k, pair n f 1 s d a) ≤
      ∑ d ∈ range (k+2), pair n f 1 s d a :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => (pair_bounds safe.sign _ _ _ _).1)
  have he : (∑ d ∈ range (k+2), if a<d then pair n f 1 s d a else 0) = front n f s (k+1) a := by
    rw [sum_range_succ']
    simp [front]
  have h2 : (∑ d ∈ range (k+2), pair n f 1 s d a) ≤
      (∑ d ∈ range (k+2), if a<d then pair n f 1 s d a else 0) + 2*((a:ℤ)+1) := by
    have h3 : (∑ d ∈ range (k+2), if d ≤ a then (2:ℤ) else 0) ≤ 2*((a:ℤ)+1) := by
      rw [← sum_filter]
      have h4 : ((range (k+2)).filter (fun d => d ≤ a)) ⊆ range (a+1) := by
        intro d hd
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hd).2)
      have := card_le_card h4
      simp only [sum_const,nsmul_eq_mul,card_range] at *
      omega
    apply le_trans _ (add_le_add_right h3 _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d _
    rcases lt_or_ge a d with h|h
    · simp [h,not_le.mpr h]
    · simpa only [if_neg (not_lt.mpr h),if_pos h,zero_add] using
        (pair_bounds safe.sign n s d a).2
  linarith only [h0,h1,h2,he]

lemma border_eq (n : ℕ) (f : ℕ → ℤ) (s p : ℕ) :
    border n f s p = ∑ a ∈ range p, front n f s p a := by
  unfold border front
  rw [sum_comm (s:=range p) (t:=range p)]
  apply sum_congr rfl
  intro t ht
  have h : (range p).filter (fun a => a < t+1) = range (t+1) := by
    ext a
    simp only [mem_filter,mem_range] at *
    omega
  rw [← sum_filter,h]
  rfl

lemma border_lower (safe : Safe n k f) (m s : ℕ) (hk : k=2*m+1) (hs : 0<s)
    (hn : m+(k-1)*s ≤ n) : (m:ℤ)*(m-1) ≤ border n f s (k+1) := by
  rw [border_eq]
  have he : (∑ a ∈ range m, ((k:ℤ)-1-2*(a+1))) = (m:ℤ)*(m-1) := by
    have hv := triangle m
    simp only [Nat.cast_add,Nat.cast_one] at hv
    rw [sum_sub_distrib,← mul_sum,hv,sum_const,card_range,nsmul_eq_mul,hk]
    push_cast
    ring
  rw [← he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show m ≤ k+1 by omega))
    (fun a _ _ => front_nonneg safe s (k+1) a))
  apply sum_le_sum
  intro a ha
  exact front_lower safe s a hs (by rw [mem_range] at ha; omega)

end Erdos176.Four
