import Erdos176.Interlace.Tolls

/-! A missing index can occur in just one orientation for a fixed shift. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def edge (L t i : ℕ) : ℤ :=
  (if i<t then 1 else 0)+1-(if i<L-t then 1 else 0)

lemma edge_ge (L t i : ℕ) : 0 ≤ edge L t i := by
  unfold edge
  split_ifs <;> omega

lemma interior (hi : edge L t i = 0) : t ≤ i ∧ i+t<L := by
  unfold edge at hi
  split_ifs at hi <;> omega

lemma edges_count (ht : t ≤ L) (hl : L ≤ k) :
    (∑ i ∈ range k, edge L t i) = 2*(t:ℤ)+k-L := by
  have he (r : ℕ) (hr : r ≤ k) : (∑ i ∈ range k, if i<r then (1:ℤ) else 0) = r := by
    have hh : (range k).filter (fun i => i<r) = range r := by
      ext
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,hh,card_range]
  unfold edge
  rw [sum_sub_distrib,sum_add_distrib,he _ (by omega),he _ (by omega),
    sum_const,card_range,nsmul_eq_mul,Nat.cast_sub ht]
  ring

def leftCost (L t i : ℕ) (w G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :=
  edge L t i*(1+G i*w d)

def rightCost (L j i : ℕ) (w G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :=
  edge L j i*(1-G i*w d)

def endCost (L t j : ℕ) (w G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) (i v : ℕ) :=
  (if Grid.diff k i v=d then leftCost L t i w G d else 0) +
  (if Grid.diff k i v=d then rightCost L j v w G d else 0)

def discarded (L t j : ℕ) (w G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :=
  ∑ i ∈ range k, (leftCost L t i w G d + rightCost L j i w G d)

lemma left_ge (hw : binary w) (hg : binary G) (d : ZMod (k+1)) (L t i : ℕ) :
    0 ≤ leftCost L t i w G d := by
  apply mul_nonneg (edge_ge ..)
  rcases hw d with hd|hd <;> rcases hg i with hi|hi <;> rw [hd,hi] <;> decide

lemma right_ge (hw : binary w) (hg : binary G) (d : ZMod (k+1)) (L j i : ℕ) :
    0 ≤ rightCost L j i w G d := by
  apply mul_nonneg (edge_ge ..)
  rcases hw d with hd|hd <;> rcases hg i with hi|hi <;> rw [hd,hi] <;> decide

lemma end_ge (hw : binary w) (hg : binary G) (d : ZMod (k+1)) (L t j i v : ℕ) :
    0 ≤ endCost L t j w G d i v := by
  unfold endCost
  split
  · exact add_nonneg (left_ge hw hg ..) (right_ge hw hg ..)
  · omega

lemma sum_end (hw : binary w) (hg : binary G) (d : ZMod (k+1)) (L t j : ℕ) :
    (∑ i ∈ range k, ∑ v ∈ range k, endCost L t j w G d i v) ≤ discarded L t j w G d := by
  have hl (i : ℕ) (_ : i ∈ range k) :
      (∑ v ∈ range k, if Grid.diff k i v=d then leftCost L t i w G d else 0)
      ≤ leftCost L t i w G d := by
    refine one_index (F:=fun v => Grid.diff k i v) d (left_ge hw hg ..) ?_
    intro a ha b hb he
    exact cast_inj_lt a b (by omega) (by omega) (sub_right_inj.mp he)
  have hr (v : ℕ) (_ : v ∈ range k) :
      (∑ i ∈ range k, if Grid.diff k i v=d then rightCost L j v w G d else 0)
      ≤ rightCost L j v w G d := by
    refine one_index (F:=fun i => Grid.diff k i v) d (right_ge hw hg ..) ?_
    intro a ha b hb he
    exact cast_inj_lt a b (by omega) (by omega) (sub_left_inj.mp he)
  simp only [endCost,discarded,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  exact add_le_add (sum_le_sum hl) (sum_le_sum hr)

lemma same_margin (G w : ZMod (k+1) → ℤ) (d : ZMod (k+1)) (ht : t ≤ L) (hl : L ≤ k) :
    discarded L t t w G d = 2*(2*(t:ℤ)+k-L) := by
  unfold discarded
  rw [← edges_count ht hl,mul_sum]
  exact sum_congr rfl fun i _ => by unfold leftCost rightCost;ring

end Erdos176.Interlace
