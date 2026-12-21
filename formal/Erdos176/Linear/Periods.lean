import Erdos176.Linear.Halves

/-! Every transition supplies an approximate period. The total error is small. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def defects (R : Finset (ZMod k)) (h : ℕ) (w : ZMod (k+1) → ℤ) :=
  weight R h (fun d => distance w d)

variable [NeZero k] {h : ℕ}

lemma Model.all_trials (M : Model k m H h f) :
    defects M.R h M.w ≤ 2*tests M.R h M.w+(6+2*badHalf M.w h)*triples M.R h := by
  have hh := M.even
  have hk := M.scale.seven
  unfold defects triples weight tests
  simp only [mul_sum,← sum_add_distrib,mul_one]
  refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
  rw [← add_assoc]
  exact trial_cost (by omega) M.even M.w _ _

lemma Model.defect_budget (M : Model k m H h f) :
    defects M.R h M.w ≤ 4*mass M.R f+8*k*errors k f (predict M.R M.σ M.w)+
      (6+2*badHalf M.w h)*(k:ℤ)^2 := by
  have hh : 0 ≤ badHalf M.w h := by
    unfold badHalf
    exact sum_nonneg fun _ _ => fault_pos _ _ _
  have hx := mul_le_mul_of_nonneg_left (triples_bound M.even M.R)
    (show 0≤6+2*badHalf M.w h by omega)
  linarith only [M.all_trials,M.test_cost,hx]

theorem Model.periods (M : Model k m H h f) :
    (H:ℤ)^11*defects M.R h M.w ≤ 100000*(k:ℤ)^3 := by
  have hH := M.scale.large
  have he := mul_le_mul_of_nonneg_left M.defect_budget (show 0≤(H:ℤ)^11 by positivity)
  have hu : (H:ℤ)^11*mass M.R f ≤ 50*(k:ℤ)^3 :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by omega : (1:ℤ)≤H) (by decide : 11≤13)) (mass_pos M.R f)) M.sums
  have hv : (H:ℤ)^11*errors k f (predict M.R M.σ M.w) ≤ 500*(k:ℤ)^2 :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by omega : (1:ℤ)≤H) (by decide : 11≤12)) (errors_nonneg _ _ _)) M.sites
  linarith only [he,hu,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℤ) k),
    mul_le_mul_of_nonneg_left (M.scale.power 11 (by decide)) (sq_nonneg (k:ℤ)),
    mul_le_mul_of_nonneg_left M.halves (sq_nonneg (k:ℤ)),show 0≤(k:ℤ)^3 by positivity]

end Erdos176.Linear
