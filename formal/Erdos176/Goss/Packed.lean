import Erdos176.Goss.Word
import GramArithmetic.Steps

/-! A successful calculation certifies the original integer matrices. -/
namespace Erdos176.Goss.Pivots.Packed
open Finset
set_option maxHeartbeats 650000

def good (n : ℕ) (T : Table) :=
  ∀ j < n, 4*(j+1) ≤ (col T j).size ∧ squares (col T j) (j+1) ≤ limit

lemma difference_eq (s : ℤ) (A : Block) {T : Table} {n i j : ℕ}
    (hn : 4*n < 4294967296) (hg : good n T) (hi : i ≤ j) (hj : j < n) :
    difference s A T i j = current s A (factor T) i j := by
  obtain ⟨hxi,hbi⟩ := hg i (by omega)
  obtain ⟨hxj,hbj⟩ := hg j hj
  have h := dot_bound (prefix_budget (show i ≤ i+1 by omega) hbi)
    (prefix_budget (show i ≤ j+1 by omega) hbj)
  rw [difference,inner_eq _ _ i (by omega) (by omega) (by omega) h,current,gram]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  simp only [factor,if_pos (show t ≤ i by omega),if_pos (show t ≤ j by omega)]

theorem check_sound (n : ℕ) (s : ℤ) (A : Block) (T : Table)
    (ht : check pivot (reserve n) n s A T) :
    Accepted n s A (factor T) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    and_assoc] at ht
  obtain ⟨hs,hn,ht⟩ := ht
  have hg : good n T := fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩
  have hh (i : ℕ) (hi : i < n) := (ht i hi).2.2
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hh j hj).2.2.2 i hij).1
    · rw [hij]
    exact ((hh i hi).2.2.2 j hij).1.symm
  · intro i _ j hj
    exact if_neg (not_le_of_gt hj)
  · intro i hi
    rw [← difference_eq _ _ hn hg (le_refl i) hi]
    exact ⟨(hh i hi).1,(hh i hi).2.1⟩
  · intro i hi
    rw [← difference_eq _ _ hn hg (le_refl i) hi]
    exact (hh i hi).2.2.1
  · intro i _ j hj hij
    rw [← difference_eq _ _ hn hg hij.le hj]
    exact ((hh j hj).2.2.2 i hij).2

lemma counts_eq (k i j m : ℕ) :
    counts k i j (divisors (j-i) m) = ∑ t ∈ range m, entry k (k^2) (t+1) i j := by
  induction m with
  | zero => simp [divisors,counts]
  | succ m ih =>
    rw [divisors,sum_range_succ,← ih,add_comm (counts _ _ _ _),entry]
    by_cases h : m+1 ∣ j-i
    · rw [if_pos h,if_pos h]
      simp only [counts,slotCount,pastSlot,lowerSlot,pow_two]
    · rw [if_neg h,if_neg h,zero_add]

lemma upper_eq (k i j : ℕ) (h : i ≤ j) (hj : j < k^2) :
    upper k (steps k) (2*mult k) (terminal k * mult k) (fun u => diagScale k * raw k u) i j =
      matrix k i j := by
  rw [← fast_upper_eq h hj]
  have hx : j-i < k^2 := by omega
  have he : (steps k)[j-i]?.getD [] = divisors (j-i) k := by
    simp [steps,hx]
  unfold upper fastUpper upperAt
  rw [he,counts_eq,incidence_eq]

def packedBlock (k : ℕ) :=
  cached k (steps k) (2*mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)

lemma packed_eq {k i j : ℕ} (hi : i < k^2) (hj : j < k^2) :
    packedBlock k i j = matrix k i j := by
  unfold packedBlock cached
  split_ifs with h
  · exact upper_eq _ _ _ h hj
  rw [upper_eq _ _ _ (le_of_not_ge h) hi,matrix_symm]

end Erdos176.Goss.Pivots.Packed
#print axioms Erdos176.Goss.Pivots.Packed.check_sound
