import Erdos176.Linear.Incidence

/-! Summing the tested comparisons by step. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def diffAt (w : ZMod p → ℤ) (d x : ZMod p) := gap (w x) (w (x-d))

def tried (k h : ℕ) (w : ZMod (k+1) → ℤ) (y d : ℕ) :=
  ∑ c ∈ range (h-3), diffAt w d (pivot k y c)

def tests (R : Finset (ZMod k)) (h : ℕ) (w : ZMod (k+1) → ℤ) :=
  ∑ t ∈ range (h-1), ∑ y ∈ rows R (t+1), tried k h w y (t+1)

variable [NeZero k] {h : ℕ}

lemma Model.at_step (M : Model k m H h f) (hl : 0<d) (hd : d<h) :
    (∑ y ∈ rows M.R d, tried k h M.w y d) ≤
      2*lineMass M.R f d + 4*errors k f (predict M.R M.σ M.w) := by
  let R := M.R
  let F := predict R M.σ M.w
  have hk := M.scale.seven
  have hp := M.even
  have ht := sum_le_sum (s:=rows R d) (fun y hy => sum_le_sum (s:=range (h-3)) (fun c hc => by
    obtain ⟨hz,hu⟩ := pivot_fits hk hp (mem_range.mp (mem_filter.mp hy).1) (mem_range.mp hc) hd
    have hr : switchAt R (pivot k y c) d := by
      rw [pivot,cast_col]
      exact (mem_filter.mp hy).2
    exact compare R (by omega) M.hf M.hs M.hw hl hz hu hr))
  simp only [sum_add_distrib] at ht
  have le1 := line_cover R hk hp hd d 0 le_rfl f
  have le2 := line_cover R hk hp hd 0 d (by omega) f
  have ha := mistake_cover R hk hp hd d 0 le_rfl (by omega) f F
  have hb := mistake_cover R hk hp hd 0 ((k+1)*d) (by omega) le_rfl f F
  have hc := mistake_cover R hk hp hd 0 0 (by omega) (by omega) f F
  have he := mistake_cover R hk hp hd 0 (k*d) (by omega)
    (Nat.mul_le_mul_right _ (Nat.le_succ k)) f F
  simp only [Nat.sub_zero,add_zero] at le1 le2 ha hb hc he
  change (∑ y ∈ rows R d, ∑ c ∈ range (h-3),
    gap (M.w (pivot k y c)) (M.w ((pivot k y c:ZMod (k+1))-d))) ≤
      2*lineMass R f d+4*errors k f F
  linarith only [ht,le1,le2,ha,hb,hc,he]

lemma Model.test_cost (M : Model k m H h f) :
    tests M.R h M.w ≤ 2*mass M.R f + 4*k*errors k f (predict M.R M.σ M.w) := by
  have hp := M.even
  have ht := sum_le_sum (s:=range (h-1)) fun t ht =>
    M.at_step (show 0<t+1 by omega) (by rw [mem_range] at ht;omega)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at ht
  have hh : (∑ t ∈ range (h-1), lineMass M.R f (t+1)) ≤ mass M.R f := by
    unfold mass Stability.total lineMass
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ =>
      sum_nonneg fun _ _ => toll_pos _ _ _ _
  unfold tests
  linarith only [ht,hh,mul_le_mul_of_nonneg_right
    (show ((h-1:ℕ):ℤ) ≤ k by omega) (errors_nonneg k f (predict M.R M.σ M.w))]

end Erdos176.Linear
