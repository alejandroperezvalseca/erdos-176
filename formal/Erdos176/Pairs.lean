import Erdos176.Kernel
namespace Erdos176
open Finset

/-- Sum from a + i*d to a + j*d in d equal steps. -/
def path (f : ℕ → ℤ) (i j : ℕ) (x : ℕ × ℕ) : ℤ :=
  ∑ t ∈ range (x.2+1), f (x.1 + i*x.2 + t*(j-i))

lemma trim_right (f : ℕ → ℤ) (i j a d : ℕ) (h : i ≤ j) :
    path f i j (a,d+1) = path f i j (a+i,d) + f (a+j*(d+1)) := by
  simp only [path, sum_range_succ _ (d+1)]
  rw [show a+i*(d+1) = a+i+i*d by ring]
  rw [show a+i+i*d+(d+1)*(j-i) = a+j*(d+1) by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left (d+1) h
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm d i, Nat.mul_comm d j] at *; omega]

lemma trim_left (f : ℕ → ℤ) (i j a d : ℕ) (h : i ≤ j) :
    path f i j (a,d+1) = path f i j (a+j,d) + f (a+i*(d+1)) := by
  simp only [path]
  rw [sum_range_succ' _ (d+1)]
  simp only [Nat.zero_mul, Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [Nat.succ_mul, Nat.mul_succ]
  congr 1
  omega

def square (f : ℕ → ℤ) (i j : ℕ) (x : ℕ × ℕ) := path f i j x ^ 2

def diff (F : ℕ × ℕ → ℤ) (i j : ℕ) (x : ℕ × ℕ) :=
  F x - (if 1 ≤ x.2 then F (x.1+i,x.2-1) else 0)
      - (if 1 ≤ x.2 then F (x.1+j,x.2-1) else 0)
      + (if 2 ≤ x.2 then F (x.1+(i+j),x.2-2) else 0)

def prodPair (f : ℕ → ℤ) (i j : ℕ) (x : ℕ × ℕ) :=
  if x.2 = 0 then f x.1 ^ 2 else 2 * f (x.1 + i*x.2) * f (x.1 + j*x.2)

lemma expand (f : ℕ → ℤ) (i j : ℕ) (hi : i ≤ j) (x : ℕ × ℕ) :
    diff (square f i j) i j x = prodPair f i j x := by
  obtain ⟨a, _|_|d⟩ := x
  · simp [diff, prodPair, square, path]
  · simp [diff, prodPair, square, path, sum_range_succ,
      show a+i+(j-i) = a+j by omega]
    ring
  · simp only [diff, square, prodPair, Nat.succ_ne_zero, if_false,
      if_pos (show 1 ≤ d+2 by omega), if_pos (show 2 ≤ d+2 by omega),
      Nat.add_sub_cancel]
    rw [show d+1+1-2 = d by omega, trim_left f i j a (d+1) hi, trim_right f i j (a+j) d hi,
        trim_left f i j (a+i) d hi, show a+j+i = a+(i+j) by omega, Nat.add_assoc a i j,
        show a+j+j*(d+1)=a+j*(d+2) by ring, show a+i+i*(d+1)=a+i*(d+2) by ring]
    ring

lemma pair_nonneg (n q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℤ) (i j : ℕ)
    (hi : i ≤ q) (hj : j ≤ q) (hij : i ≤ j) :
    0 ≤ ∑ x ∈ box n, wt n q x * prodPair f i j x := by
  have h : 0 ≤ ∑ x ∈ box n, (wt n q x - extWt n q 1 i x - extWt n q 1 j x +
      extWt n q 2 (i+j) x) * square f i j x :=
    sum_nonneg fun x _ => mul_nonneg (coeff_nonneg n q i j hi hj x) (sq_nonneg _)
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] at h
  rw [shift n q 1 i hq (by omega), shift n q 1 j hq (by omega),
    shift n q 2 (i+j) hq (by omega)] at h
  simp_rw [← expand f i j hij, diff, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  exact h

end Erdos176
