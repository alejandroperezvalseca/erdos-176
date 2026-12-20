import Erdos176.Quartic.Moment
import Erdos176.Quartic.Mass

/-! The 9/5 bound, with exact finite-length rounding. -/
namespace Erdos176.Quartic

theorem general (n q : ℕ) (b : ℤ) (hq : 2 ≤ q) (hn : q ≤ n)
    (hb : b < (q:ℤ)+1)
    (hs : 9*(q:ℤ)*(((q:ℤ)+1)*q+((q:ℤ)+1-b)) ≤ 5*n*((q:ℤ)+1-b))
    (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+q*d < n ∧ b < ap (q+1) f a d ^ 2 := by
  by_contra he
  have hsmall : ∀ a d : ℕ, 0 < a → 0 < d → a+q*d<n → ap (q+1) f a d ^ 2 ≤ b := by
    intro a d ha hd hl
    exact le_of_not_gt fun h => he ⟨a,d,ha,hd,hl,h⟩
  have h1 := mul_le_mul_of_nonneg_left (moment n q (by omega) f hf b hsmall)
    (show (0:ℤ) ≤ 9*q by omega)
  have h2 := mul_lt_mul_of_pos_left (mass_strict n q hq hn) (sub_pos.mpr hb)
  have h3 := mul_le_mul_of_nonneg_right hs (diag_nonneg n)
  linarith only [h1,h2,h3]

/-- Exactly the ceiling of 9(k²-1)/5, minus one, for k at least 3. -/
def bound (k : ℕ) := (9*(k^2-1)+4)/5-1

theorem two (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ) (hf : ∀ t, f t ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ bound k ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let n := (9*((q+1)^2-1)+4)/5
  have hq : 2 ≤ q := by omega
  have hnn : q ≤ n := by
    have hh : q+1 ≤ (q+1)^2 := by nlinarith
    unfold n
    omega
  have hc : 9*((q:ℤ)^2+2*q) ≤ 5*n := by
    have h : 9*((q+1)^2-1) ≤ 5*n := by unfold n; omega
    have e : (q+1)^2-1=q^2+2*q := by
      have : (q+1)^2=q^2+2*q+1 := by ring
      omega
    rw [e] at h
    exact_mod_cast h
  have hs : 9*(q:ℤ)*(((q:ℤ)+1)*q+((q:ℤ)+1-1)) ≤ 5*n*((q:ℤ)+1-1) := by
    linarith only [mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg q)]
  obtain ⟨a,d,ha,hd,hl,he⟩ := general n q 1 hq hnn (by omega) hs f hf
  refine ⟨a,d,ha,hd,?_,?_⟩
  · change a+q*d ≤ n-1
    omega
  · have hh : |ap (q+1) f a d|^2 = ap (q+1) f a d ^ 2 := by
      rw [abs_eq_max_neg, max_def]
      split <;> ring
    have h0 := abs_nonneg (ap (q+1) f a d)
    change 2 ≤ |ap (q+1) f a d|
    by_contra h
    have h1 : |ap (q+1) f a d| ≤ 1 := by omega
    nlinarith

end Erdos176.Quartic

#print axioms Erdos176.Quartic.general
#print axioms Erdos176.Quartic.two
