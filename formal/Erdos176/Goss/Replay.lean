import GramArithmetic
import Erdos176.Goss.Diagonal
import Erdos176.Goss.Slots

/-!
An executable form of the matrix criterion. All arithmetic is unbounded.
A candidate factor is built a column at a time and then checked against the
pivot equations. The soundness proof works with any candidate array.
-/
namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

lemma accumulate_eq (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    accumulate f n acc = acc + ∑ t ∈ range n, f t := by
  induction n generalizing acc with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate,ih,sum_range_succ]
    ring

lemma incidence_eq (k i j : ℕ) :
    incidenceSum k i j = ∑ d ∈ range k, entry k (k^2) (d+1) i j := by
  change accumulate (fun d => entry k (k^2) (d+1) i j) k 0 = _
  rw [accumulate_eq,zero_add]

/-- Only use the direct formula in the upper triangle. -/
def fastUpper (k : ℕ) : Block :=
  upperAt k (2 * mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)

def fast (k : ℕ) : Block :=
  atSite k (2 * mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)

lemma fast_upper_eq {k i j : ℕ} (h : i ≤ j) (hj : j < k^2) :
    fastUpper k i j = matrix k i j := by
  have hi := lt_of_le_of_lt h hj
  unfold fastUpper upperAt matrix weighted
  rw [regular_entry hi h,incidence_eq]
  simp only [window, terminal_slot hi, terminal_slot hj]

lemma matrix_symm (k i j : ℕ) : matrix k i j = matrix k j i := by
  have he (a d : ℕ) : window k a d i j = window k a d j i := mul_comm _ _
  unfold matrix weighted regular
  by_cases h : i = j
  · rw [h]
  simp only [he,h,Ne.symm h, if_false]

lemma fast_eq {k i j : ℕ} (hi : i < k^2) (hj : j < k^2) :
    fast k i j = matrix k i j := by
  change (if i ≤ j then fastUpper k i j else fastUpper k j i) = _
  split_ifs with h
  · exact fast_upper_eq h hj
  rw [fast_upper_eq (le_of_not_ge h) hi,matrix_symm]

lemma splitInner_eq (x y : Array ℤ) (n p m : ℕ) :
    splitInner x y n p m = (p : ℤ) - m +
      ∑ t ∈ range n, (x[t]?.getD 0) * (y[t]?.getD 0) := by
  induction n generalizing p m with
  | zero => simp [splitInner]
  | succ t ih =>
    rw [splitInner,sum_range_succ]
    generalize x[t]?.getD 0 = a
    generalize y[t]?.getD 0 = b
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    all_goals
      simp [ha,hb,ih,abs_of_neg,abs_of_nonneg,
        show ¬a < 0 → 0 ≤ a from le_of_not_gt, show ¬b < 0 → 0 ≤ b from le_of_not_gt]
      ring

lemma diff_eq (s : ℤ) (A : Block) (T : Rows) {i j : ℕ} (h : i ≤ j) :
    diff s A T i j = current s A (factors T) i j := by
  unfold diff inner current gram
  rw [splitInner_eq]
  simp only [Nat.cast_zero,sub_zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  simp only [factors,if_pos (show t ≤ i by omega),if_pos (show t ≤ j by omega)]

def test (n : ℕ) := testRows pivot (reserve n) n

theorem test_sound (n : ℕ) (s : ℤ) (A : Block) (T : Rows) (ht : test n s A T) :
    Accepted n s A (factors T) := by
  simp only [test,testRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ht
  refine ⟨ht.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((ht.2 j hj).2 i hij).1
    · rw [hij]
    exact ((ht.2 i hi).2 j hij).1.symm
  · intro i _ j hj
    exact if_neg (not_le_of_gt hj)
  · intro i hi
    rw [← diff_eq s A T (le_refl i)]
    exact ⟨(ht.2 i hi).1.1,(ht.2 i hi).1.2.1⟩
  · intro i hi
    rw [← diff_eq s A T (le_refl i)]
    exact (ht.2 i hi).1.2.2
  · intro i _ j hj hij
    rw [← diff_eq s A T hij.le]
    exact ((ht.2 j hj).2 i hij).2

def propose (n : ℕ) := buildRows pivot (reserve n) n

def passes (n : ℕ) (A : Block) : Bool :=
  let s := chooseScale n A
  test n s A (propose n s A)

theorem transfer {n : ℕ} {s : ℤ} {A B U : Block}
    (h : Accepted n s A U) (same : ∀ i < n, ∀ j < n, A i j = B i j) :
    Accepted n s B U := by
  have he (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      current s B U i j = current s A U i j := by rw [current, ← same i hi j hj]; rfl
  refine ⟨h.scale,?_,h.triangular,?_,?_,?_⟩
  · intro i hi j hj
    rw [← same i hi j hj,← same j hj i hi,h.symm i hi j hj]
  · intro i hi
    rw [he i hi i hi]
    exact h.budget i hi
  · intro i hi
    rw [he i hi i hi]
    exact h.root i hi
  · intro i hi j hj hij
    rw [he i hi j hj]
    exact h.round i hi j hj hij

def replay (k : ℕ) : Bool :=
  let z := k^2 / 2
  passes (z+1) (plus z (fast k)) && passes z (minus z (fast k))

theorem replay_sound {k : ℕ} (hk : 3 ≤ k) (ho : k%2=1)
    (ht : replay k) : ForcesTwo (k^2) k := by
  let z := k^2 / 2
  have hmod : k^2%2 = 1 := by rw [Nat.pow_mod,ho]
  have hz : k^2 = 2*z+1 := by unfold z; omega
  have hf (i j : ℕ) (hi : i ≤ z) (hj : j ≤ z) :
      fast k i j = matrix k i j ∧ fast k i (flip z j) = matrix k i (flip z j) :=
    ⟨fast_eq (by omega) (by omega),fast_eq (by omega) (by unfold flip; omega)⟩
  obtain ⟨hp,hm⟩ := Bool.and_eq_true _ _ |>.mp ht
  have he := test_sound (z+1) _ (plus z (fast k)) _ hp
  have hd := test_sound z _ (minus z (fast k)) _ hm
  apply of_matrix hk ho
  change Certified z (matrix k)
  refine ⟨_,_,_,_,transfer he ?_,transfer hd ?_⟩
  · intro i hi j hj
    obtain ⟨h1,h2⟩ := hf i j (by omega) (by omega)
    simp only [plus,h1,h2]
  · intro i hi j hj
    obtain ⟨h1,h2⟩ := hf i j (by omega) (by omega)
    simp only [minus,h1,h2]

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.replay_sound
