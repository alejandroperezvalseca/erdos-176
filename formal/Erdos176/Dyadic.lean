import Erdos176.Root
import Mathlib.Data.Nat.Sqrt

/-! Dyadic shifts. Integer coefficients avoid divisions. -/
namespace Erdos176
open Finset

def dyad (L : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range L, (2:ℤ)^(L-1-j) * g (2^j)

lemma dyad_succ (L : ℕ) (g : ℕ → ℤ) :
    dyad (L+1) g = 2*dyad L g + g (2^L) := by
  unfold dyad
  rw [sum_range_succ,mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [show L-j=L-1-j+1 by omega, pow_succ]
  ring

lemma dyad_id (L : ℕ) :
    2*dyad L (fun h => (h:ℤ)) = (L:ℤ)*2^L := by
  induction L with
  | zero => simp [dyad]
  | succ L ih =>
    rw [dyad_succ,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ,pow_succ]
    linarith

def charge (r : ℤ) (h : ℕ) := min (4*(h:ℤ)^2) (r^2)

lemma envelope (L : ℕ) (r : ℤ) (hr : 0 ≤ r) :
    dyad L (charge r) ≤ 2*((2:ℤ)^L)^2 ∧
    (r ≤ (2:ℤ)^L → dyad L (charge r) ≤ 4*2^L*r-r^2) := by
  induction L with
  | zero =>
    simp only [dyad, range_zero,sum_empty,pow_zero]
    constructor
    · norm_num
    intro hr'
    nlinarith
  | succ L ih =>
    rw [dyad_succ]
    simp only [charge,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℤ) L]
    have h1 := min_le_left (4*((2:ℤ)^L)^2) (r^2)
    have h2 := min_le_right (4*((2:ℤ)^L)^2) (r^2)
    constructor
    · linarith only [h1,ih.1]
    intro ht
    by_cases h : r ≤ (2:ℤ)^L
    · linarith only [ih.2 h,h2]
    · have h3 := mul_nonneg (show 0 ≤ r-(2:ℤ)^L by omega)
        (show 0 ≤ (2:ℤ)^L*2-r by omega)
      nlinarith only [ih.1,h2,h3,mul_le_mul_of_nonneg_left (show (2:ℤ)^L ≤ r by omega)
        (show 0 ≤ (2:ℤ)^L by positivity)]

lemma envelope' (L : ℕ) (r : ℤ) (hr : 0 ≤ r) :
    dyad L (charge r) ≤ 4*2^L*r := by
  obtain ⟨hb,hc⟩ := envelope L r hr
  by_cases h : r ≤ (2:ℤ)^L
  · linarith [hc h,sq_nonneg r]
  · nlinarith [mul_le_mul_of_nonneg_left (show (2:ℤ)^L ≤ r by omega) (show 0 ≤ (2:ℤ)^L by positivity)]

lemma local_charge (t x y : ℤ) (h : ℕ) (hh : 3*(h:ℤ) ≤ t) (hx : |x| ≤ t) (hy : |y| ≤ t)
    (hd : |x-y| ≤ 2*(h:ℤ)) :
    (x-y)^2 ≤ charge (t-|x|) h + charge (t-|y|) h := by
  have he : |x-y| ≤ max (t-|x|) (t-|y|) := by
    simp only [abs_eq_max_neg] at *
    omega
  have h2 : (x-y)^2 ≤ 4*(h:ℤ)^2 := by
    rw [abs_le] at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]
  have hn (r : ℤ) : 0 ≤ charge r h :=
    le_min (by positivity) (sq_nonneg _)
  rcases le_max_iff.mp he with h1|h1
  · apply le_add_of_le_of_nonneg _ (hn _)
    apply le_min h2
    rw [abs_le] at h1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2)]
  · apply le_add_of_nonneg_of_le (hn _)
    apply le_min h2
    rw [abs_le] at h1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2)]

end Erdos176
