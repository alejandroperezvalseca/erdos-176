import Erdos176.Pairs
import Erdos176.Mass

namespace Erdos176
open Finset

def ap (k : ℕ) (f : ℕ → ℤ) (a d : ℕ) : ℤ :=
  ∑ i ∈ range k, f (a+i*d)

def cross (f : ℕ → ℤ) (i j : ℕ) (x : ℕ × ℕ) : ℤ :=
  if i = j then 0 else prodPair f i j x

lemma cross_nonneg (n q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) (i j : ℕ)
    (hi : i ≤ q) (hj : j ≤ q) :
    0 ≤ ∑ x ∈ box n, wt n q x * cross f i j x := by
  by_cases he : i = j
  · simp [cross, he]
  simp only [cross, if_neg he]
  rcases le_total i j with hij|hji
  · exact pair_nonneg n q hq f i j hi hj hij
  have hs : prodPair f i j = prodPair f j i := by
    funext x
    unfold prodPair
    split <;> ring
  rw [hs]
  exact pair_nonneg n q hq f j i hj hi hji

lemma cross_sum (q : ℕ) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) (x : ℕ × ℕ) :
    ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), cross f i j x =
    if x.2 = 0 then ((q:ℤ)+1)*q
    else 2*(ap (q+1) f x.1 x.2 ^ 2 - ((q:ℤ)+1)) := by
  by_cases hd : x.2 = 0
  · have e : ∀ i ∈ range (q+1), ∑ j ∈ range (q+1), cross f i j x = (q:ℤ) := by
      intro i hi
      have g : ∀ j, cross f i j x = 1 - (if i=j then 1 else 0) := by
        intro j
        simp only [cross, prodPair, if_pos hd, hf]
        split <;> simp
      simp [g,sum_sub_distrib,hi]
    rw [sum_congr rfl e, if_pos hd]
    simp
  · have e : ∀ i ∈ range (q+1), ∑ j ∈ range (q+1), cross f i j x =
        2*f (x.1+i*x.2)*ap (q+1) f x.1 x.2 - 2 := by
      intro i hi
      have g : ∀ j, cross f i j x = 2*f (x.1+i*x.2)*f (x.1+j*x.2) -
            (if i=j then 2 else 0) := by
        intro j
        simp only [cross, prodPair, if_neg hd]
        split
        · subst j
          rw [mul_assoc, ← sq, hf]
          ring
        · ring
      simp [g, ap, sum_sub_distrib, hi, mul_sum]
    rw [sum_congr rfl e, if_neg hd, sum_sub_distrib, ← sum_mul, ← mul_sum]
    simp only [ap,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

lemma moment (n q : ℕ) (hn : 0 < n) (hq : 1 ≤ q) (f : ℕ → ℤ)
    (hf : ∀ t, f t ^ 2 = 1) (b : ℤ)
    (hb : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<n → ap (q+1) f a d ^ 2 ≤ b) :
    2*(((q:ℤ)+1)-b)*(total n q - diagonal n) ≤ ((q:ℤ)+1)*q*diagonal n := by
  have h : 0 ≤ ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
      ∑ x ∈ box n, wt n q x * cross f i j x :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      cross_nonneg n q hq f i j (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)
  have e : ∀ i, ∑ j ∈ range (q+1), ∑ x ∈ box n, wt n q x * cross f i j x =
      ∑ x ∈ box n, wt n q x * ∑ j ∈ range (q+1), cross f i j x := by
    intro i
    simp only [mul_sum]
    exact sum_comm
  simp_rw [e] at h
  rw [sum_comm] at h
  simp only [← mul_sum, cross_sum q f hf] at h
  let k := (q:ℤ)+1
  let g (x : ℕ × ℕ) := wt n q x * (if x.2=0 then (1:ℤ) else 0)
  have h' : 0 ≤ ∑ x ∈ box n, (k*q*g x - 2*(k-b)*(wt n q x - g x)) := by
    apply h.trans
    apply sum_le_sum
    intro x _
    by_cases hw : wt n q x = 0
    · simp [g,hw]
    obtain ⟨ha,hx⟩ := wt_support hw
    by_cases hd : x.2 = 0
    · simp only [g, k, if_pos hd]
      exact le_of_eq (by ring)
    · have h1 := mul_le_mul_of_nonneg_left (hb x.1 x.2 ha (by omega) hx) (wt_nonneg n q x)
      simp only [g,k,if_neg hd,mul_zero]
      linarith
  have hg : ∑ x ∈ box n, g x = diagonal n := zero_mass n q hn
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hg] at h'
  exact sub_nonneg.mp h'

end Erdos176
