import Erdos176.Linear.Odd

/-! Translation distance on a cycle and the boundary of a subset. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma walk (x y z : ℤ) : gap x z ≤ gap x y + gap y z := by
  by_cases h : x=y
  · subst y
    simp [gap]
  have hx : gap x y = 1 := if_neg h
  have hh := (gap_bounds x z).2
  have hu := (gap_bounds y z).1
  omega

def distance [NeZero p] (w : ZMod p → ℤ) (d : ZMod p) :=
  ∑ x, gap (w x) (w (x-d))

lemma distance_pos [NeZero p] (w : ZMod p → ℤ) (d : ZMod p) :
    0 ≤ distance w d := by
  unfold distance
  exact sum_nonneg fun _ _ => (gap_bounds _ _).1

lemma translate_sub [NeZero p] (F : ZMod p → ℤ) (d : ZMod p) :
    (∑ x, F (x-d)) = ∑ x, F x := by
  simp only [sub_eq_add_neg,shift_right]

lemma subtract_sum [NeZero p] (F : ZMod p → ℤ) (d : ZMod p) :
    (∑ x, F (d-x)) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.subLeft d) _ _ (by intro i;rfl)

lemma distance_add [NeZero p] (w : ZMod p → ℤ) (a b : ZMod p) :
    distance w (a+b) ≤ distance w a + distance w b := by
  unfold distance
  conv => rhs;rhs;rw [← translate_sub (fun x => gap (w x) (w (x-b))) a]
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← sub_sub]; exact walk _ _ _

lemma distance_mul [NeZero p] (w : ZMod p → ℤ) (a : ZMod p) (j : ℕ) :
    distance w (j*a) ≤ (j:ℤ)*distance w a := by
  induction j with
  | zero => simp [distance,gap]
  | succ j ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (distance_add w _ _).trans (add_le_add ih le_rfl)

def paint (R : Finset (ZMod k)) (x : ZMod k) : ℤ :=
  if x ∈ R then 1 else 0

def crossing (R : Finset (ZMod k)) (x y : ZMod k) : ℤ :=
  if x ∉ R ∧ y ∈ R then 1 else 0

lemma crossing_nonneg (R : Finset (ZMod k)) (x y : ZMod k) :
    0≤crossing R x y := by unfold crossing;split <;> decide

lemma painted (R : Finset (ZMod k)) (x y : ZMod k) :
    gap (paint R x) (paint R y) = 2*crossing R x y + paint R x - paint R y := by
  by_cases hx : x∈R <;> by_cases hy : y∈R <;> simp [gap,paint,crossing,hx,hy]

lemma total_crossing [NeZero k] (R : Finset (ZMod k)) :
    (∑ x, ∑ y, crossing R x y) = (Rᶜ.card:ℤ)*R.card := by
  have ht (x : ZMod k) :
      (∑ y, crossing R x y) = if x ∈ Rᶜ then (R.card:ℤ) else 0 := by
    by_cases h : x ∈ R
    · simp [crossing,h]
    simp only [crossing,mem_compl,h,not_false_eq_true,true_and,if_true,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  simp only [ht,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

lemma boundary [NeZero k] (R : Finset (ZMod k)) :
    (∑ j, distance (paint R) j) = 2*(Rᶜ.card:ℤ)*R.card := by
  unfold distance
  rw [sum_comm]
  have hh (x : ZMod k) :
      (∑ j, gap (paint R x) (paint R (x-j))) = ∑ y, gap (paint R x) (paint R y) :=
    subtract_sum (fun y => gap (paint R x) (paint R y)) x
  simp_rw [hh,painted]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,total_crossing,sum_const,
    card_univ,nsmul_eq_mul]
  ring

end Erdos176.Linear
