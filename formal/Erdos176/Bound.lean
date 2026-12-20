import Erdos176.Moment
import Mathlib.Tactic.Positivity

namespace Erdos176
open Finset

lemma strict_mass (q R : ℕ) (hq : 2 ≤ q) (hr : 0 < R) :
    ((R:ℤ)-2)*diagonal (q*R) < 4*(total (q*R) q - diagonal (q*R)) := by
  have hp := total_mass q R (by omega)
  have hd := diag_mass (q*R)
  rw [Nat.cast_mul] at hd
  have he : 6 * (4*(total (q*R) q - diagonal (q*R)) - ((R:ℤ)-2)*diagonal (q*R)) =
      (q:ℤ)*R^2*((q:ℤ)^2-1) := by
    calc
      _ = 24 * total (q*R) q - ((R:ℤ)+2) * (6 * diagonal (q*R)) := by ring
      _ = _ := by rw [hp,hd]; unfold P; ring
  have hpos : 0 < (q:ℤ)^2-1 := by
    have h : 2 ≤ (q:ℤ) := by omega
    nlinarith
  have hpos' : 0 < (q:ℤ)*R^2*((q:ℤ)^2-1) := by positivity
  linarith only [he,hpos']

lemma diag_nonneg (n : ℕ) : 0 ≤ diagonal n :=
  sum_nonneg fun _ _ => wt_nonneg _ _ _

/-- An arithmetic progression of q+1 terms, contained in [1,q*R-1], whose squared
sum is greater than b. Only q ≥ 2 is required, with no primality or parity restriction. -/
theorem general (q R : ℕ) (hq : 2 ≤ q) (hr : 0 < R) (b : ℤ)
    (hb : b < (q:ℤ)+1) (hs : 2*((q:ℤ)+1)*q ≤ ((q:ℤ)+1-b)*(R-2 : ℤ))
    (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+q*d < q*R ∧ b < ap (q+1) f a d ^ 2 := by
  by_contra hn
  have hsmall : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<q*R → ap (q+1) f a d ^ 2 ≤ b := by
    intro a d ha hd hl
    exact le_of_not_gt fun h => hn ⟨a,d,ha,hd,hl,h⟩
  have h1 := moment (q*R) q (by positivity) (by omega) f hf b hsmall
  have h2 := mul_lt_mul_of_pos_left (strict_mass q R hq hr) (sub_pos.mpr hb)
  have h3 := mul_le_mul_of_nonneg_right hs (diag_nonneg (q*R))
  linarith only [h1,h2,h3]

/-- At threshold two, the length 2*(k^2 - 1)-1 suffices for k ≥ 3. -/
theorem two (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ 2*k^2-3 ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨a,d,ha,hd,hl,hs⟩ := general q (2+2*(q+1)) (by omega) (by omega) 1
    (by omega) (by simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]; exact le_of_eq (by ring)) f hf
  refine ⟨a,d,ha,hd,?_,?_⟩
  · have he : 2*(q+1)^2 = q*(2+2*(q+1))+2 := by ring
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    omega
  · have he : |ap (q+1) f a d|^2 = ap (q+1) f a d ^ 2 := by
      rw [abs_eq_max_neg, max_def]
      split <;> ring
    have h0 := abs_nonneg (ap (q+1) f a d)
    change 2 ≤ |ap (q+1) f a d|
    by_contra h
    have hh : |ap (q+1) f a d| ≤ 1 := by omega
    nlinarith

/-- A squared sum at least k is exactly the square-root threshold. -/
theorem root (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
      a+(k-1)*d ≤ 2*(k-1)+2*k*(k-1)^2-1 ∧ (k:ℤ) ≤ ap k f a d ^ 2 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨a,d,ha,hd,hl,hs⟩ := general q (2+2*(q+1)*q) (by omega) (by omega) q
    (by omega) (by simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]; exact le_of_eq (by ring)) f hf
  refine ⟨a,d,ha,hd,?_,?_⟩
  · have he : 2*q+2*(q+1)*q^2 = q*(2+2*(q+1)*q) := by ring
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    omega
  · simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
    omega

end Erdos176
