import Erdos176.Linear.Tests

/-! Reflect a tested half interval, paying for the opposite pairs and the six omitted sites. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero p] {h : ℕ}

lemma decreasing (F : ZMod p → ℤ) (y : ZMod p) :
    (∑ i ∈ range p, F (y-((i+1:ℕ):ZMod p))) = ∑ i, F i := by
  have he (i : ℕ) : y-((i+1:ℕ):ZMod p)=y-1-(i:ZMod p) := by push_cast;ring
  simp_rw [he]
  rw [Grid.sum_range_cycle (fun i => F (y-1-i)),subtract_sum]

lemma split_half (F : ZMod p → ℤ) (y : ZMod p) (hp : 2*h=p) :
    (∑ i, F i) =
      ∑ i ∈ range h, (F (y-((i+1:ℕ):ZMod p))+F (y-((i+1:ℕ):ZMod p)+h)) := by
  rw [← decreasing F y,sum_add_distrib]
  conv => lhs;arg 1;rw [← hp,two_mul]
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : - (h:ZMod p) = (h:ZMod p) := neg_eq_of_add_eq_zero_left (double_h h hp.symm)
  rw [add_assoc,Nat.cast_add,← sub_sub,sub_eq_add_neg y,he]
  congr 1
  ring

lemma half_cap (F : ZMod p → ℤ) (hf : ∀ x, 0≤F x) (y : ZMod p) (hp : h≤p) :
    (∑ i ∈ range h, F (y-((i+1:ℕ):ZMod p))) ≤ ∑ i, F i := by
  rw [← decreasing F y]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hp) fun _ _ _ => hf _

omit [NeZero p] in
lemma diff_move (w : ZMod p → ℤ) (h : ℕ) (d x : ZMod p) :
    diffAt w d (x+h) ≤ diffAt w d x + fault w h x + fault w h (x-d) := by
  have hu := walk (w (x+h)) (-w x) (w (x-d+h))
  have hv := walk (-w x) (-w (x-d)) (w (x-d+h))
  have he : gap (-w x) (-w (x-d)) = gap (w x) (w (x-d)) := by simp [gap]
  rw [he,gap_symm (-w (x-d))] at hv
  unfold diffAt fault
  rw [show x+h-d=x-d+h by ring]
  omega

lemma extend_half (w : ZMod p → ℤ) (d y : ZMod p) (hp : 2*h=p) :
    distance w d ≤
      2*(∑ c ∈ range h, diffAt w d (y-((c+1:ℕ):ZMod p)))+2*badHalf w h := by
  have ha := half_cap (fault w h) (fault_pos w h) y (by omega : h≤p)
  have hb := half_cap (fault w h) (fault_pos w h) (y-d) (by omega : h≤p)
  have ht := sum_le_sum (s:=range h) fun c _ => diff_move w h d (y-((c+1:ℕ):ZMod p))
  have he (c : ℕ) : y-((c+1:ℕ):ZMod p)-d=y-d-((c+1:ℕ):ZMod p) := by ring
  simp only [sum_add_distrib,he] at ht
  change (∑ x, diffAt w d x) ≤ _
  rw [split_half (diffAt w d) y hp,sum_add_distrib,badHalf]
  linarith only [ht,ha,hb]

lemma trial_cost (hw : 3≤h) (hp : 2*h=k+1) (w : ZMod (k+1) → ℤ) (y d : ℕ) :
    distance w d ≤ 2*tried k h w y d+6+2*badHalf w h := by
  have hu := extend_half w (d:ZMod (k+1)) (y:ZMod (k+1)) hp
  let F (c : ℕ) := diffAt w d ((y:ZMod (k+1))-((c+1:ℕ):ZMod (k+1)))
  have he : (∑ c ∈ range h, F c) ≤ tried k h w y d+3 := by
    conv => lhs;arg 1;rw [← Nat.sub_add_cancel hw]
    rw [sum_range_add]
    have ht : (∑ c ∈ range (h-3), F c) = tried k h w y d := by
      simp only [F,tried,pivot,cast_row]
    rw [ht]
    have hh := sum_le_sum (s:=range 3) fun i _ =>
      (show F (h-3+i)≤1 from (gap_bounds _ _).2)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    exact add_le_add le_rfl (by exact_mod_cast hh)
  unfold F at he
  linarith only [hu,he]

end Erdos176.Linear
