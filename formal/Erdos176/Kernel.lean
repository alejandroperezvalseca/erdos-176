import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sum-of-squares certificate for every pair of slots in a progression. -/
namespace Erdos176
open Finset

/-- Our interval consists of natural numbers strictly between 0 and n. -/
def box (n : ℕ) := (range n) ×ˢ (range n)

/-- The start and the common difference are the two coordinates of x. -/
def wt (n q : ℕ) (x : ℕ × ℕ) : ℤ :=
  (x.1 : ℤ) * ((n - (x.1 + q * x.2) : ℕ) : ℤ)

/-- Weight after extending an interval by c steps and shifting its start back by h. -/
def extWt (n q c h : ℕ) (x : ℕ × ℕ) : ℤ :=
  ((x.1 - h : ℕ) : ℤ) * ((n - (x.1 + q * x.2 + (q*c-h)) : ℕ) : ℤ)

lemma wt_nonneg (n q : ℕ) (x : ℕ × ℕ) : 0 ≤ wt n q x :=
  mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

lemma wt_support {n q : ℕ} {x : ℕ × ℕ} (h : wt n q x ≠ 0) :
    0 < x.1 ∧ x.1 + q*x.2 < n := by
  unfold wt at h
  constructor
  · by_contra hn
    simp [show x.1 = 0 by omega] at h
  · by_contra hn
    simp [show n - (x.1 + q*x.2) = 0 by omega] at h

lemma ext_support {n q c h : ℕ} {x : ℕ × ℕ} (e : extWt n q c h x ≠ 0) :
    h < x.1 ∧ x.1 + q*x.2 + (q*c-h) < n := by
  unfold extWt at e
  constructor
  · by_contra hn
    simp [show x.1 - h = 0 by omega] at e
  · by_contra hn
    simp [show n - (x.1 + q*x.2 + (q*c-h)) = 0 by omega] at e

lemma products {a b c d u v w z : ℤ}
    (h₁ : 0 ≤ a-b-c+d) (h₂ : 0 ≤ u-v-w+z)
    (h₃ : d ≤ b) (h₄ : d ≤ c) (h₅ : v ≤ u) (h₆ : w ≤ u)
    (h₇ : 0 ≤ d) (h₈ : 0 ≤ u) :
    0 ≤ a*u-b*v-c*w+d*z := by
  linarith only [mul_nonneg h₁ h₈, mul_nonneg h₇ h₂,
    mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₅),
    mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₆)]

lemma coeff_nonneg (n q i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) (x : ℕ × ℕ) :
    0 ≤ wt n q x - extWt n q 1 i x - extWt n q 1 j x + extWt n q 2 (i+j) x := by
  unfold wt extWt
  simp only [Nat.mul_one, Nat.mul_two]
  apply products <;> omega

/-- The bijection on nonzero terms sends (a,d) to (a-h,d+c). -/
lemma shift (n q c h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q*c) (F : ℕ × ℕ → ℤ) :
    ∑ x ∈ box n, extWt n q c h x * F x =
    ∑ x ∈ box n, wt n q x * (if c ≤ x.2 then F (x.1+h,x.2-c) else 0) := by
  have eq (a d : ℕ) (ha : h ≤ a) : wt n q (a-h,d+c) = extWt n q c h (a,d) := by
    simp only [wt, extWt, Nat.mul_add]
    rw [show a-h+(q*d+q*c) = a+q*d+(q*c-h) by omega]
  refine sum_bij_ne_zero (fun x _ _ => (x.1-h,x.2+c)) ?_ ?_ ?_ ?_
  · rintro ⟨a,d⟩ _ hv
    have e := ext_support (left_ne_zero_of_mul hv)
    simp only at e
    have hd : d+c ≤ q*(d+c) := Nat.le_mul_of_pos_left _ hq
    rw [Nat.mul_add] at hd
    simp only [box, mem_product, mem_range]
    omega
  · rintro ⟨a,d⟩ _ hv ⟨a',d'⟩ _ hv' he
    have e := ext_support (left_ne_zero_of_mul hv)
    have e' := ext_support (left_ne_zero_of_mul hv')
    simp only [Prod.mk.injEq] at e e' he ⊢
    omega
  · rintro ⟨a,d⟩ _ hv
    have e := wt_support (left_ne_zero_of_mul hv)
    simp only at e hv
    have hd : c ≤ d := by
      by_contra hn
      simp [hn] at hv
    have h1 : h ≤ q*d := hh.trans (Nat.mul_le_mul_left q hd)
    have h2 : d ≤ q*d := Nat.le_mul_of_pos_left _ hq
    refine ⟨(a+h,d-c), ?_, ?_, ?_⟩
    · simp only [box, mem_product, mem_range]
      omega
    · have he := eq (a+h) (d-c) (by omega)
      rw [Nat.add_sub_cancel, Nat.sub_add_cancel hd] at he
      simp only [if_pos hd] at hv
      rwa [← he]
    · simp [Nat.sub_add_cancel hd]
  · rintro ⟨a,d⟩ _ hv
    have e := ext_support (left_ne_zero_of_mul hv)
    simp only at e
    simp only [eq a d (by omega), if_pos (Nat.le_add_left c d), Nat.add_sub_cancel,
      Nat.sub_add_cancel (show h ≤ a by omega)]

end Erdos176
