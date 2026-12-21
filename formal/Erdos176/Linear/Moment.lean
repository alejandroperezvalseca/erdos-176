import Erdos176.Linear.Squares

/-! The upper bound on the second moment and the cost of the approximate periods. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k] {h J : ℕ}

lemma Model.pair_upper (M : Model k m H h f) (hi : i<k+1) (hj : j<k+1) :
    (H:ℤ)^11*(∑ d, productAt M.w d i j) ≤
      (if i=j then (H:ℤ)^11*((k:ℤ)+1)^2 else 0)+10000*(k:ℤ)^2 := by
  by_cases he : i=j
  · subst j
    rw [product_diag M.hw,if_pos rfl,Nat.cast_succ]
    linarith only [sq_nonneg (k:ℤ)]
  have hn : (j:ZMod (k+1))-i≠0 := by
    intro ht
    exact he (cast_inj_lt i j hi hj (sub_eq_zero.mp ht).symm)
  rw [product_shift,if_neg he,zero_add]
  exact M.average _ hn

theorem Model.moment_upper (M : Model k m H h f) (hJ : J≤k+1) :
    (H:ℤ)^11*(∑ d, moment M.w J d) ≤
      J*(H:ℤ)^11*((k:ℤ)+1)^2+10000*(J:ℤ)^2*(k:ℤ)^2 := by
  have he (i : ℕ) (hi : i∈range J) :
      (∑ j ∈ range J, if i=j then (H:ℤ)^11*((k:ℤ)+1)^2 else 0) =
        (H:ℤ)^11*((k:ℤ)+1)^2 := by simp [hi]
  have hu := sum_le_sum (s:=range J) fun i hi => sum_le_sum (s:=range J) fun j hj =>
    M.pair_upper (lt_of_lt_of_le (mem_range.mp hi) hJ) (lt_of_lt_of_le (mem_range.mp hj) hJ)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul] at hu
  simp_rw [expand]
  rw [sum_comm]
  have hx (i : ℕ) :
      (∑ d, ∑ j ∈ range J, productAt M.w d i j) =
        ∑ j ∈ range J, ∑ d, productAt M.w d i j := sum_comm
  simp_rw [hx]
  simp only [← mul_sum] at hu
  linarith only [hu]

omit [NeZero k] in
lemma moment_subset (w : ZMod (k+1) → ℤ) (J : ℕ) (hp : 2*h=k+1) :
    (∑ t ∈ range (h-1), moment w J ((t+1:ℕ):ZMod (k+1))) ≤ ∑ d, moment w J d := by
  rw [← Grid.sum_range_cycle,sum_range_succ']
  apply le_trans _ (le_add_of_nonneg_right (moment_pos w J _))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => moment_pos _ _ _

theorem Model.moment_lower (M : Model k m H h f) (J : ℕ) :
    (J:ℤ)^2*((k:ℤ)+1)*triples M.R h ≤
      (k:ℤ)*(∑ d, moment M.w J d) + 4*(J:ℤ)^3*defects M.R h M.w := by
  have he : (J:ℤ)^2*((k:ℤ)+1)*triples M.R h ≤
      weight M.R h (fun d => moment M.w J d) + 4*(J:ℤ)^3*defects M.R h M.w := by
    unfold defects triples weight
    simp only [mul_sum,← sum_add_distrib,mul_one]
    refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
    simpa only [Nat.cast_succ] using moment_floor M.hw ((t+1:ℕ):ZMod (k+1)) J
  refine he.trans (add_le_add ?_ le_rfl)
  exact (weight_cap M.R h (u:=fun d => moment M.w J d) (fun _ => moment_pos _ _ _)).trans
    (mul_le_mul_of_nonneg_left (moment_subset M.w J M.even) (Nat.cast_nonneg _))

end Erdos176.Linear
