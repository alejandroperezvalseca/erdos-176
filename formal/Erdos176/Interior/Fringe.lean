import Erdos176.Interior.Mask

/-!
For any fixed step, an excluded index can appear at most once in the
selected orientation. Its sign determines which of the two ends it can be.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

def fringe (k j i : ℕ) : ℤ :=
  (if i < j+3 then 1 else 0) + 1 - (if i < k-(j+3) then 1 else 0)

lemma fringe_nonneg (k j i : ℕ) : 0 ≤ fringe k j i := by
  unfold fringe
  split_ifs <;> omega

lemma sum_fringe (hj : j+3 ≤ k) :
    (∑ i ∈ range k, fringe k j i) = 2*((j:ℤ)+3) := by
  have he (r : ℕ) (hr : r ≤ k) : (∑ i ∈ range k, if i<r then (1:ℤ) else 0) = r := by
    have hh : (range k).filter (fun i => i<r) = range r := by
      ext
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,hh,card_range]
  unfold fringe
  rw [sum_sub_distrib,sum_add_distrib,he _ hj,he _ (Nat.sub_le _ _),
    sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hj]
  push_cast
  ring

lemma one_index {F : ℕ → ZMod (k+1)} (d : ZMod (k+1)) {c : ℤ} (hc : 0 ≤ c)
    (hi : ∀ a < k, ∀ b < k, F a = F b → a=b) :
    (∑ i ∈ range k, if F i = d then c else 0) ≤ c := by
  by_cases h : ∃ t ∈ range k, F t=d
  · obtain ⟨t,ht,he⟩ := h
    rw [sum_eq_single_of_mem t ht,if_pos he]
    intro i hit hne
    exact if_neg (fun eq => hne (hi i (mem_range.mp hit) t (mem_range.mp ht) (eq.trans he.symm)))
  push Not at h
  rw [sum_eq_zero (fun i hi => if_neg (h i hi))]
  exact hc

def incoming (k j : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i : ℕ) :=
  if maincol k f i = w d then fringe k j i else 0

def outgoing (k j : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i : ℕ) :=
  if maincol k f i = w d then 0 else fringe k j i

def edges (k j : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :=
  (if Grid.diff k i v=d then incoming k j w f d i else 0) +
  (if Grid.diff k i v=d then outgoing k j w f d v else 0)

lemma edges_nonneg (k j : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :
    0 ≤ edges k j w f d i v := by
  have := fringe_nonneg k j i
  have := fringe_nonneg k j v
  unfold edges incoming outgoing
  split_ifs <;> omega

lemma edge_total (hj : j+3 ≤ k) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) :
    (∑ i ∈ range k, ∑ v ∈ range k, edges k j w f d i v) ≤ 2*((j:ℤ)+3) := by
  have hl (i : ℕ) (_ : i ∈ range k) :
      (∑ v ∈ range k, if Grid.diff k i v=d then incoming k j w f d i else 0)
      ≤ incoming k j w f d i := by
    refine one_index (F:=fun v => Grid.diff k i v) d ?_ ?_
    · unfold incoming
      split
      · exact fringe_nonneg _ _ _
      · exact le_rfl
    · intro a ha b hb he
      exact cast_inj_lt a b (by omega) (by omega) (sub_right_inj.mp he)
  have hr (v : ℕ) (_ : v ∈ range k) :
      (∑ i ∈ range k, if Grid.diff k i v=d then outgoing k j w f d v else 0)
      ≤ outgoing k j w f d v := by
    refine one_index (F:=fun i => Grid.diff k i v) d ?_ ?_
    · unfold outgoing
      split
      · exact le_rfl
      · exact fringe_nonneg _ _ _
    · intro a ha b hb he
      exact cast_inj_lt a b (by omega) (by omega) (sub_left_inj.mp he)
  have hu (i : ℕ) : incoming k j w f d i + outgoing k j w f d i = fringe k j i := by
    unfold incoming outgoing
    split <;> simp
  simp only [edges,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  refine (add_le_add (sum_le_sum hl) (sum_le_sum hr)).trans ?_
  rw [← sum_add_distrib]
  simp_rw [hu]
  exact (sum_fringe hj).le

def toll (k : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) (i v : ℕ) :=
  if Grid.diff k i v = d then turn k f i v else 0

def tolls (k : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  ∑ i ∈ range k, ∑ v ∈ range k, toll k f d i v

lemma toll_nonneg (safe : Safe (k^2) k f) (hk : 2 ≤ k) (d : ZMod (k+1))
    {i v : ℕ} (hi : i<k) (hv : v<k) : 0 ≤ toll k f d i v := by
  unfold toll
  split
  · exact (turn_cases safe hk hi hv).1
  · exact le_rfl

lemma tolls_nonneg (safe : Safe (k^2) k f) (hk : 2 ≤ k) (d : ZMod (k+1)) :
    0 ≤ tolls k f d :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hv =>
    toll_nonneg safe hk d (mem_range.mp hi) (mem_range.mp hv)

lemma tolls_total (safe : Safe (k^2) k f) (hk : 2 ≤ k) (S : Finset (ZMod (k+1))) :
    (∑ d ∈ S, tolls k f d) ≤ 4*(k:ℤ) := by
  have hs : (∑ d ∈ S, tolls k f d) ≤ ∑ d, tolls k f d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => tolls_nonneg safe hk d)
  apply le_trans hs
  unfold tolls
  rw [sum_comm]
  have he (i : ℕ) : (∑ d, ∑ v ∈ range k, toll k f d i v) =
      ∑ v ∈ range k, turn k f i v := by
    rw [sum_comm]
    simp [toll]
  simp_rw [he]
  exact turn_total safe

end Erdos176.Interior
