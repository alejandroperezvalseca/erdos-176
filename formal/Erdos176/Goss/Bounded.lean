import Erdos176.Goss.Pivots

/-!
Numerical ranges for the integer matrix proof. These estimates apply to
an arbitrary partial dot product, including products taken in tiled order.
All statements are over the mathematical integers.
-/
namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 450000

def limit : ℤ := 2^62-1

/-- Two square budgets control both signs of every partial dot product. -/
theorem dot_bound {J : Finset ℕ} {u v : ℕ → ℤ}
    (hu : ∑ i ∈ J, (u i)^2 ≤ limit) (hv : ∑ i ∈ J, (v i)^2 ≤ limit) :
    |∑ i ∈ J, u i * v i| ≤ limit := by
  have pair (i : ℕ) (_ : i ∈ J) :
      2 * (u i * v i) ≤ (u i)^2 + (v i)^2 :=
    by linarith only [sq_nonneg (u i - v i)]
  have opp (i : ℕ) (_ : i ∈ J) :
      -(2 * (u i * v i)) ≤ (u i)^2 + (v i)^2 :=
    by linarith only [sq_nonneg (u i + v i)]
  have hp := sum_le_sum pair
  have hm := sum_le_sum opp
  rw [← mul_sum,sum_add_distrib] at hp
  rw [sum_neg_distrib,← mul_sum,sum_add_distrib] at hm
  exact abs_le.mpr ⟨by linarith only [hm,hu,hv],by linarith only [hp,hu,hv]⟩

theorem update_bound {J : Finset ℕ} {u v : ℕ → ℤ} {a : ℤ}
    (hu : ∑ i ∈ J, (u i)^2 ≤ limit) (hv : ∑ i ∈ J, (v i)^2 ≤ limit)
    (ha : |a| ≤ limit) :
    -(2^63) < a - ∑ i ∈ J, u i * v i ∧ a - ∑ i ∈ J, u i * v i < 2^63 := by
  have hx := abs_le.mp (dot_bound hu hv)
  rw [abs_le] at ha
  unfold limit at ha hx
  omega

variable {n : ℕ} {s : ℤ} {A U : Block}

/-- For an accepted block, the square budget follows from the initial
diagonal bound. It also holds for every subset of the factor rows. -/
theorem column_budget (h : Accepted n s A U) {i : ℕ} (hi : i < n)
    (ha : s * A i i ≤ limit) {J : Finset ℕ} (hj : J ⊆ range n) :
    (∑ t ∈ J, (U t i)^2) ≤ limit := by
  have hr := accepted_diag h i hi
  have hl : 0 ≤ reserve n := by
    unfold reserve radius
    omega
  unfold residual gram at hr
  have hs : (∑ t ∈ J, (U t i)^2) ≤ ∑ t ∈ range n, (U t i)^2 :=
    sum_le_sum_of_subset_of_nonneg hj (fun t _ _ => sq_nonneg _)
  simp only [sq] at hs ⊢
  linarith only [hs,ha,hr,hl]

theorem signed_factor (h : Accepted n s A U) {i : ℕ} (hi : i < n)
    (ha : s * A i i ≤ limit) {t : ℕ} (ht : t < n) :
    -(2^31) < U t i ∧ U t i < 2^31 := by
  have hl := column_budget h hi ha (singleton_subset_iff.mpr (mem_range.mpr ht))
  rw [sum_singleton,limit] at hl
  constructor
  · by_contra! hle
    linarith only [hl,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2^31)
      (show (2:ℤ)^31 ≤ -U t i by omega) 2]
  · by_contra! hle
    linarith only [hl,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2^31) hle 2]

theorem signed_update (h : Accepted n s A U) {i j : ℕ} (hi : i < n) (hj : j < n)
    (ha : ∀ a < n, ∀ b < n, |s * A a b| ≤ limit)
    {J : Finset ℕ} (hJ : J ⊆ range n) :
    -(2^63) < s * A i j - ∑ t ∈ J, U t i * U t j ∧
    s * A i j - ∑ t ∈ J, U t i * U t j < 2^63 :=
  update_bound (u := fun t => U t i) (v := fun t => U t j)
    (column_budget h hi (abs_le.mp (ha i hi i hi)).2 hJ)
    (column_budget h hj (abs_le.mp (ha j hj j hj)).2 hJ) (ha i hi j hj)

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.signed_factor
#print axioms Erdos176.Goss.Pivots.signed_update
