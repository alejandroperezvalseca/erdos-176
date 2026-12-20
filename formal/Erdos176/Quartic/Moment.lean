import Erdos176.Quartic.Discrete

/-! Quadratic forms on residue classes and the weighted second moment. -/
namespace Erdos176.Quartic
open Finset
set_option maxHeartbeats 900000

lemma slot (n q i r : ℕ) (hr : 1 ≤ r) (hi : i+r ≤ q) (f : ℕ → ℤ) :
    (∑ x ∈ box n, coeff n q i r x * square f 0 r x) =
    ∑ x ∈ box n, weight n q x * cross f i (i+r) x := by
  let F := square f 0 r
  have he (x : ℕ × ℕ) : cross f i (i+r) x = diff F 0 r (x.1+i*x.2,x.2) := by
    rw [cross, if_neg (show i ≠ i+r by omega),expand f 0 r (by omega)]
    simp only [prodPair,zero_mul,add_zero,add_mul,add_assoc]
    split
    · rename_i e
      simp [e]
    · rfl
  unfold coeff
  simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [move_sum n q i r 0 0 hr hi (by simp),move_sum n q i r 1 r hr hi (by simp),
    move_sum n q i r 1 0 hr hi (by simp),move_sum n q i r 2 r hr hi (by omega)]
  simp only [he, diff,F,zero_add,add_zero, Nat.sub_zero,if_pos (Nat.zero_le _),
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

lemma sep_nonneg (n h r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℤ) :
    0 ≤ ∑ i ∈ range (h+1), ∑ x ∈ box n, weight n (h+r) x * cross f i (i+r) x := by
  have he (i : ℕ) (hi : i ∈ range (h+1)) :=
    slot n (h+r) i r hr (by rw [mem_range] at hi; omega) f
  rw [← sum_congr rfl he, sum_comm]
  apply sum_nonneg
  intro x _
  rw [← sum_mul]
  exact mul_nonneg (coeff_sum n h r hr x) (sq_nonneg _)

lemma group_triangle (q : ℕ) (F : ℕ → ℕ → ℤ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0)
    (hg : ∀ r, 1 ≤ r → r ≤ q → 0 ≤ ∑ i ∈ range (q-r+1), F i (i+r)) :
    0 ≤ ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), F i j := by
  let A (i j : ℕ) := if i < j then F i j else 0
  let B (i r : ℕ) := if i+r ≤ q then A i (i+r) else 0
  have he (i j : ℕ) : F i j = A i j + A j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [A,h,not_lt.mpr h.le]
    · simp [A,h,hd]
    · simp [A,h,not_lt.mpr h.le,hs j i]
  have hrow (i : ℕ) : ∑ j ∈ range (q+1), A i j = ∑ r ∈ range (q+1), B i r := by
    have e (j : ℕ) (hx : A i j ≠ 0) : i < j := by
      by_contra ht
      simp [A,ht] at hx
    refine sum_bij_ne_zero (fun j _ _ => j-i) ?_ ?_ ?_ ?_
    · intro j hj _
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hj))
    · intro j _ hj k _ hk eq
      change j-i = k-i at eq
      have := e j hj
      have := e k hk
      omega
    · intro r hr hr'
      unfold B at hr'
      split at hr'
      · rename_i h
        exact ⟨i+r,mem_range.mpr (by omega),hr',Nat.add_sub_cancel_left i r⟩
      · contradiction
    · intro j hj hj'
      have h := e j hj'
      rw [mem_range] at hj
      change A i j = B i (j-i)
      simp [B,Nat.add_sub_of_le h.le,show j ≤ q by omega]
  have hn : 0 ≤ ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), A i j := by
    simp_rw [hrow]
    rw [sum_comm]
    apply sum_nonneg
    intro r hr
    rw [mem_range] at hr
    by_cases h : r=0
    · simp [h,B,A]
    have h1 : (∑ i ∈ range (q-r+1), B i r) = ∑ i ∈ range (q+1), B i r := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range] at hi
      simp [B, show ¬ i+r ≤ q by omega]
    rw [← h1]
    have h2 (i : ℕ) (hi : i ∈ range (q-r+1)) : B i r = F i (i+r) := by
      rw [mem_range] at hi
      simp only [B,A, if_pos (show i+r ≤ q by omega), if_pos (show i < i+r by omega)]
    rw [sum_congr rfl h2]
    exact hg r (by omega) (by omega)
  calc
    _ ≤ (∑ i ∈ range (q+1), ∑ j ∈ range (q+1), A i j) +
        (∑ j ∈ range (q+1), ∑ i ∈ range (q+1), A i j) :=
      add_nonneg hn (by rw [sum_comm]; exact hn)
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => (he i j).symm

lemma total_nonneg (n q : ℕ) (f : ℕ → ℤ) :
    0 ≤ ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
      ∑ x ∈ box n, weight n q x * cross f i j x := by
  apply group_triangle
  · intro i j
    apply sum_congr rfl
    intro x _
    have hs : cross f i j x = cross f j i x := by
      by_cases e : i = j
      · rw [e]
      simp only [cross, if_neg e, if_neg (Ne.symm e), prodPair]
      split <;> ring
    rw [hs]
  · intro i
    simp [cross]
  · intro r hr hq
    have hh := sep_nonneg n (q-r) r hr f
    rwa [Nat.sub_add_cancel hq] at hh

lemma moment (n q : ℕ) (hn : 0 < n) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) (b : ℤ)
    (hb : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<n → ap (q+1) f a d ^ 2 ≤ b) :
    2*(((q:ℤ)+1)-b)*(mass n q - diag n) ≤ ((q:ℤ)+1)*q*diag n := by
  have h := total_nonneg n q f
  have e : ∀ i, ∑ j ∈ range (q+1), ∑ x ∈ box n, weight n q x * cross f i j x =
      ∑ x ∈ box n, weight n q x * ∑ j ∈ range (q+1), cross f i j x := by
    intro i
    simp only [mul_sum]
    exact sum_comm
  simp_rw [e] at h
  rw [sum_comm] at h
  simp only [← mul_sum, cross_sum q f hf] at h
  let k := (q:ℤ)+1
  let g (x : ℕ × ℕ) := weight n q x * (if x.2=0 then (1:ℤ) else 0)
  have h' : 0 ≤ ∑ x ∈ box n, (k*q*g x - 2*(k-b)*(weight n q x - g x)) := by
    apply h.trans
    apply sum_le_sum
    intro x _
    by_cases hw : weight n q x = 0
    · simp [g,hw]
    obtain ⟨ha,hx⟩ := support hw
    by_cases hd : x.2 = 0
    · simp only [g, k, if_pos hd]
      exact le_of_eq (by ring)
    · have h1 := mul_le_mul_of_nonneg_left (hb x.1 x.2 ha (by omega) hx) (weight_nonneg n q x)
      simp only [g,k,if_neg hd,mul_zero]
      linarith
  have hg : ∑ x ∈ box n, g x = diag n := zero_step n q hn
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hg] at h'
  exact sub_nonneg.mp h'

end Erdos176.Quartic
#print axioms Erdos176.Quartic.moment
