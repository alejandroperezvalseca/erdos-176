import Erdos176.Linear.Tolls

/-! The majority on the mixed part of each full column has few errors. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def majority (R : Finset (ZMod k)) (f : ℕ → ℤ) (b : ZMod (k+1)) :=
  vote (∑ i ∈ indexSet R b.val, f (b.val+i*(k+1)))

lemma majority_binary (R : Finset (ZMod k)) (f : ℕ → ℤ) :
    binary (majority R f) := fun _ => vote_sign _

def mixedLoss (R : Finset (ZMod k)) (f : ℕ → ℤ) (x : ℕ) :=
  if (x:ZMod k) ∈ R then gap (f x) (majority R f x) else 0

def feeAt (R : Finset (ZMod k)) (f : ℕ → ℤ) (b i j : ℕ) :=
  if i<j then fee R f (b+i*(k+1)) (j-i) else 0

lemma feeAt_pos (R : Finset (ZMod k)) (f : ℕ → ℤ) (b i j : ℕ) :
    0 ≤ feeAt R f b i j := by
  unfold feeAt
  split
  · exact fee_pos _ _ _ _
  · exact le_rfl

lemma two_rows (hk : 2≤k) :
    (∑ j ∈ range k, if j<k-2 then (0:ℤ) else 2) = 4 := by
  conv => lhs;arg 1;rw [← Nat.sub_add_cancel hk]
  rw [sum_range_add,sum_eq_zero (s:=range (k-2)) (fun j hj => if_pos (mem_range.mp hj))]
  simp only [not_lt.mpr (Nat.le_add_right _ _),if_false,sum_const,card_range,nsmul_eq_mul]
  decide

lemma one_index (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hk : 2≤k) (hb : b<k+1) (hi : i ∈ indexSet R b) :
    (∑ j ∈ indexSet R b, if i<j then 2*gap (f (b+i*(k+1))) (f (b+j*(k+1))) else 0) ≤
      (∑ j ∈ range k, feeAt R f b i j)+4 := by
  let L (j : ℕ) := if j<k-2 then (0:ℤ) else 2
  have hp (j : ℕ) : 0 ≤ L j := by unfold L;split <;> decide
  rw [← two_rows hk,← sum_add_distrib]
  refine le_trans (b:=∑ j ∈ indexSet R b, (feeAt R f b i j+L j)) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
      add_nonneg (feeAt_pos _ _ _ _ _) (hp _))
  refine sum_le_sum fun j hj => ?_
  by_cases hl : i<j
  · rw [if_pos hl]
    by_cases hjk : j<k-2
    · have eq : b+i*(k+1)+(k+1)*(j-i) = b+j*(k+1) := by
        rw [mul_comm (k+1),add_assoc,← add_mul,Nat.add_sub_of_le hl.le]
      have ht := fee_covers R hf (mem_filter.mp hi).2
        (d:=j-i) (by rw [eq]; exact (mem_filter.mp hj).2)
        (by omega) (by rw [eq];exact inside hk hb hjk)
      rw [eq] at ht
      rwa [feeAt,if_pos hl,show L j=0 from if_pos hjk,add_zero]
    rw [show L j = 2 from if_neg hjk]
    have := feeAt_pos R f b i j
    have := (gap_bounds (f (b+i*(k+1))) (f (b+j*(k+1)))).2
    omega
  rw [if_neg hl]
  exact add_nonneg (feeAt_pos _ _ _ _ _) (hp _)

lemma one_mixed [NeZero k] (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hk : 2≤k) (hb : b<k+1) :
    (R.card:ℤ)*(∑ i ∈ range k, mixedLoss R f (b+i*(k+1))) ≤
      (∑ i ∈ range k, ∑ j ∈ range k, feeAt R f b i j)+R.card*4 := by
  let C := indexSet R b
  let u (i : ℕ) := f (b+i*(k+1))
  have he : (∑ i ∈ range k, mixedLoss R f (b+i*(k+1))) =
      ∑ i ∈ C, gap (u i) (vote (∑ j ∈ C, u j)) := by
    simp only [C,u,mixedLoss,cast_col,majority,val_cast _ hb,indexSet,sum_filter]
  rw [he,← index_size R b]
  refine (pair_cost C u (fun _ => hf _)).trans ?_
  have hu := sum_le_sum (s:=C) (fun i hi => one_index R hf hk hb hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  refine hu.trans (add_le_add ?_ le_rfl)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
    sum_nonneg fun j _ => feeAt_pos _ _ _ _ _

theorem mixed_errors [NeZero k] (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hk : 2≤k) :
    (R.card:ℤ)*(∑ x ∈ range (k*(k+1)), mixedLoss R f x) ≤
      2*mass R f+4*(k+1:ℤ)*R.card := by
  have hu := sum_le_sum (s:=range (k+1)) (fun b hb => one_mixed R hf hk (mem_range.mp hb))
  rw [← mul_sum,column_sums,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hu
  unfold feeAt at hu
  linarith only [hu,fee_total R f]

end Erdos176.Linear
