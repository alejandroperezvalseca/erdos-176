import Erdos176.Kernel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos176
open Finset

def diagonal (n : ℕ) : ℤ := ∑ a ∈ range n, wt n 0 (a,0)
def total (n q : ℕ) : ℤ := ∑ x ∈ box n, wt n q x

lemma single_mass (n q d : ℕ) :
    6 * ∑ a ∈ range n, wt n q (a,d) =
      let m : ℤ := ((n - q*d : ℕ) : ℤ)
      m^3-m := by
  let m := n-q*d
  have he : ∑ a ∈ range n, wt n q (a,d) = ∑ a ∈ range m, wt n q (a,d) := by
    symm
    apply sum_subset (range_mono (Nat.sub_le n (q*d)))
    intro a ha h
    rw [mem_range] at ha
    simp only [mem_range] at h
    simp [wt, show n-(a+q*d)=0 by omega]
  rw [he, mul_sum]
  let g (a : ℕ) := (a : ℤ) * (a-1 : ℤ) * (3*(m : ℤ) - 2*a + 1)
  have e : ∀ a ∈ range m, 6 * wt n q (a,d) = g (a+1) - g a := by
    intro a ha
    rw [mem_range] at ha
    have hc : ((n-(a+q*d) : ℕ) : ℤ) = (m : ℤ) - a := by unfold m at *; omega
    simp only [wt,g,hc,Nat.cast_add,Nat.cast_one]
    ring
  rw [sum_congr rfl e, sum_range_sub]
  simp only [g,m,Nat.cast_zero]
  ring

lemma diag_mass (n : ℕ) : 6 * diagonal n = (n : ℤ)^3-n := by
  simpa [diagonal] using single_mass n 0 0

def P (q : ℕ) (u : ℤ) : ℤ := (q : ℤ)^3*u^2*(u+1)^2 - 2*q*u*(u+1)

lemma total_mass (q R : ℕ) (hq : 1 ≤ q) :
    24 * total (q*R) q = P q R := by
  simp only [total,box,sum_product]
  rw [sum_comm]
  have he : ∑ d ∈ range (q*R), ∑ a ∈ range (q*R), wt (q*R) q (a,d) =
      ∑ d ∈ range R, ∑ a ∈ range (q*R), wt (q*R) q (a,d) := by
    symm
    apply sum_subset (range_mono (Nat.le_mul_of_pos_left _ hq))
    intro d _ hd
    simp only [mem_range,not_lt] at hd
    have h := Nat.mul_le_mul_left q hd
    apply sum_eq_zero
    intro a _
    simp [wt, show q*R-(a+q*d)=0 by omega]
  rw [he,mul_sum]
  let g (d : ℕ) := -P q ((R : ℤ)-d)
  have e : ∀ d ∈ range R, 24 * (∑ a ∈ range (q*R), wt (q*R) q (a,d)) =
      g (d+1)-g d := by
    intro d hd
    rw [mem_range] at hd
    have h := Nat.mul_le_mul_left q (le_of_lt hd)
    rw [show (24 : ℤ)=4*6 by decide, mul_assoc, single_mass]
    simp only [Nat.cast_sub h,Nat.cast_mul,g,P,Nat.cast_add,Nat.cast_one]
    ring
  rw [sum_congr rfl e, sum_range_sub]
  simp [g,P]

lemma zero_mass (n q : ℕ) (hn : 0 < n) :
    (∑ x ∈ box n, wt n q x * (if x.2 = 0 then (1:ℤ) else 0)) = diagonal n := by
  simp [box, sum_product, diagonal, wt, hn]

end Erdos176
