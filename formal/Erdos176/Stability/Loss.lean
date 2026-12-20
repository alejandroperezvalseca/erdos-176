import Erdos176.Stability.Energy
import Erdos176.Period.Balance

/-! Every pair of opposite signs in one column needs a nonzero (k+1)-term sum. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

/-- The first k-1 entries of each column modulo k+1. -/
def loss (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  ((k:ℤ)-1)^2 - (ap (k-1) f i (k+1))^2

lemma loss_nonneg (h : Period.Signs f) (hk : 1 ≤ k) (i : ℕ) :
    0 ≤ loss k f i := by
  have hh := Period.step_le h (k-1) i (k+1)
  rw [abs_le,Nat.cast_sub hk,Nat.cast_one] at hh
  unfold loss
  linarith only [mul_nonneg (show 0 ≤ (k:ℤ)-1+ap (k-1) f i (k+1) by omega)
    (show 0 ≤ (k:ℤ)-1-ap (k-1) f i (k+1) by omega)]

lemma width_square (hk : 1 ≤ k) : (k-1)*(k+1)+1=k^2 := by
  rw [Nat.sub_mul,one_mul,mul_add,mul_one,sq]
  have := Nat.mul_le_mul_right k hk
  omega

lemma sign_shift (x y z w : ℤ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (hz : z%2=0) (h : w+x=z+y) : 2*(1+(-1)*x*y) ≤ z^2+w^2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · linarith only [sq_nonneg z,sq_nonneg w]
  · have hh : 2 ≤ z+w ∨ z+w ≤ -2 := by omega
    rcases hh with h1|h1 <;> nlinarith
  · have hh : 2 ≤ z+w ∨ z+w ≤ -2 := by omega
    rcases hh with h1|h1 <;> nlinarith
  · linarith only [sq_nonneg z,sq_nonneg w]

lemma loss_row (h : Period.Signs f) (hk : 1 ≤ k) (ho : k%2=1)
    (d : ℕ) (hd : d<k) :
    row ((k-1)*(k+1)) f (-1) (k+1) d ≤
    ∑ a ∈ range (width k d), ap (k+1) f a d ^ 2 := by
  let g (a : ℕ) := ap (k+1) f a d ^ 2
  let z := (k-1)*(k+1)
  let m := z-(k+1)*d
  have he := width_eq (k:=k) d hd.le
  have hh := width_square hk
  have h1 := Nat.mul_le_mul_left (k+1) (show d ≤ k-1 by omega)
  rw [mul_comm (k+1) (k-1)] at h1
  have h2 : d+m ≤ width k d := by
    unfold m z
    rw [Nat.succ_mul] at h1 ⊢
    omega
  have eq : row z f (-1) (k+1) d =
      ∑ a ∈ range m, pair z f (-1) (k+1) d a := by
    symm
    apply sum_subset (range_mono (Nat.sub_le _ _))
    intro a _ ha
    rw [mem_range] at ha
    exact if_neg (by omega)
  have ih (a : ℕ) (_ : a ∈ range m) :
      2*pair z f (-1) (k+1) d a ≤ g a + g (a+d) := by
    unfold pair
    split
    · have hpar := Period.sum_parity h (k+1) a d
      exact sign_shift _ _ _ _ (h a) (h (a+(k+1)*d)) (by omega) (Period.step_move _ _ _ _)
    · exact le_trans (by norm_num : (2:ℤ)*0 ≤ 0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle (s : ℕ) (hs : s ≤ width k d) :
      (∑ a ∈ range s, g a) ≤ ∑ a ∈ range (width k d), g a :=
    sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun _ _ _ => sq_nonneg _)
  have hu := sum_le_sum ih
  rw [← mul_sum,sum_add_distrib] at hu
  have h3 := hle _ h2
  rw [sum_range_add] at h3
  have h4 : 0 ≤ ∑ a ∈ range d, g a := sum_nonneg (fun _ _ => sq_nonneg _)
  have eq' (a) : g (d+a) = g (a+d) := by rw [add_comm]
  simp only [eq'] at h3
  change row z f (-1) (k+1) d ≤ ∑ a ∈ range (width k d), g a
  rw [eq]
  linarith only [h3,h4,hu,hle m (by omega)]

lemma loss_total (h : Period.Signs f) (hk : 1 ≤ k) (ho : k%2=1) :
    (∑ i ∈ range (k+1), loss k f i) ≤ 2*budget k f := by
  let z := (k-1)*(k+1)
  have hL (i : ℕ) (hi : i ∈ range (k+1)) :
      loss k f i = 2*column z f (-1) (k+1) (k-1) i := by
    rw [mem_range] at hi
    have he : z=(k-1)*(k+1)+0 := by simp [z]
    have hne : k-1 ≤ z := by
      unfold z
      rw [mul_add,mul_one]
      omega
    have hc := column_count h z (k+1) (k-1) i (k-1) (-1)
      (short_iff he (by omega) hi) (by omega) hne
    rw [Nat.cast_sub hk,Nat.cast_one] at hc
    unfold loss
    linarith only [hc]
  rw [sum_congr rfl hL,← mul_sum,← partition _ _ _ _ _ (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro t ht
  rw [mem_range] at ht
  exact loss_row h hk ho _ (by omega)

end Erdos176.Stability
