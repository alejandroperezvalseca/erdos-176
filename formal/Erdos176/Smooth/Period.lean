import Erdos176.Smooth.Pairing

/-! A periodic probe loses only the omitted step. All other terms cancel in each column. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {H : Circle k → Circle k → ℤ} {T A : ℤ} {u : ℕ → ℤ}

lemma col_complete (hk : 1 ≤ k) (f : ℕ → ℤ) (hr : ∀ b d, |H b d| ≤ T) (j : ℕ)
    (hs : Period.Signs f) {b : ℕ} (hb : b<k+1) :
    |∑ r ∈ range (height k j), ∑ d ∈ used k (Center.cell k j b r),
      contrast k j f (Center.cell k j b r)*lift H (ray j (Center.cell k j b r) d)| ≤
        T*spread k j f b := by
  let F (d : Circle k) := H (b-j*d) d
  let g (r : ℕ) := contrast k j f (Center.cell k j b r)
  have he (r : ℕ) (hrr : r ∈ range (height k j)) :
      (∑ d ∈ used k (Center.cell k j b r),
       contrast k j f (Center.cell k j b r)*lift H (ray j (Center.cell k j b r) d)) =
        g r*((∑ d, F d)-F 0) - g r*F (missing k (Center.cell k j b r)) := by
    have hh := complete hk (core_in (cell_core hb (mem_range.mp hrr))) F
    simp only [lift,ray,Int.cast_sub,Int.cast_mul,Int.cast_natCast,cell_mod,← mul_sum]
    change g r*(∑ d ∈ used k (Center.cell k j b r), F d) = _
    rw [hh]
    ring
  have hh : ∑ r ∈ range (height k j), g r = 0 := contrast_sum j f hb
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,hh,zero_mul,zero_sub,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (r : ℕ) (_ : r ∈ range (height k j)) :
      |g r*F (missing k (Center.cell k j b r))| ≤ T*magnitude k j f (Center.cell k j b r) := by
    unfold g
    rw [abs_mul,mul_comm,contrast_abs hs]
    exact mul_le_mul_of_nonneg_right (hr _ _) (magnitude_nonneg hs _ _ _)
  have ht := sum_le_sum hi
  rwa [← mul_sum,mag_sum j f hb] at ht

lemma periodic_cross (hs : Period.Signs f) (hk : 1 ≤ k) (hj : j≤k)
    (hr : ∀ b d, |H b d| ≤ T) :
    |bracket k (test k j f) (lift H)| ≤ T*variance k j f := by
  rw [bracket,sum_lift hk hj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [variance,mul_sum]
  exact sum_le_sum fun _ hb => col_complete hk f hr j hs (mem_range.mp hb)

lemma test_potential (hs : Period.Signs f) (hk : 1 ≤ k) (hj : j≤k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    |bracket k (test k j f) (potential k L u f)| ≤ 2*A*((k:ℤ)-1)*variance k j f :=
  periodic_cross hs hk hj fun b d => kernel_bound L u _ b d (V_bound hs hk) hu ha

lemma ends_potential (hs : Period.Signs f) (hk : 1 ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    bracket k (ends k f) (potential k L u f) ≤ 4*A*((k:ℤ)-1)*variance k 0 f := by
  rw [ends,both_bracket hk _ _ (potential_flip _ _ _ _)]
  linarith only [(abs_le.mp (test_potential hs hk (Nat.zero_le k) hu ha)).2]

end Erdos176.Smooth
