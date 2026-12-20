import GramArithmetic.Packed
import Erdos176.Goss.Replay
import Erdos176.Goss.Bounded

/-!
The byte loop is an exact dot product modulo 2^64. Checking each column's
sum of squares with unbounded integers makes the signed conversion exact.
-/
namespace Erdos176.Goss.Pivots.Packed
open Finset
set_option maxHeartbeats 650000

lemma read_eq (a : Row) (i : USize) (t : ℕ) (ht : i.toNat = 4*(t+1))
    (h0 : 4 ≤ i) (h1 : i.toNat ≤ a.size) :
    Int64.ofInt (unpack a t) = (read a i h0 h1).toInt64 := by
  have he : USize.ofNat (4*(t+1)) = i := by rw [← ht]; simp
  unfold unpack
  simp only [he,dif_pos (And.intro h0 h1)]
  rw [← Int32.toInt_toInt64,Int64.ofInt_toInt]

lemma sliced_eq (x y : Row) (t : ℕ) (i : USize) (acc : Int64)
    (ht : i.toNat = 4*t) (hx : i.toNat ≤ x.size) (hy : i.toNat ≤ y.size) :
    sliced x y i acc hx hy =
      acc + Int64.ofInt (∑ r ∈ range t, unpack x r * unpack y r) := by
  induction t generalizing i acc with
  | zero =>
    have he : ¬4 ≤ i := by rw [USize.le_iff_toNat_le]; simp [ht]
    rw [sliced,dif_neg he]
    simp
  | succ t ih =>
    have h0 : 4 ≤ i := by rw [USize.le_iff_toNat_le,ht]; simp
    have hu : (i-4).toNat = 4*t := by
      rw [USize.toNat_sub_of_le i 4 h0,ht]
      have : (4:USize).toNat=4 := by simp
      omega
    rw [sliced,dif_pos h0,ih _ _ hu,sum_range_succ,Int64.ofInt_add,Int64.ofInt_mul,
      read_eq x i t ht h0 hx,read_eq y i t ht h0 hy]
    rw [Int64.add_assoc,Int64.add_comm (_ * _)]

lemma inner_mod (x y : Row) (t : ℕ) (ht : 4*t < 4294967296)
    (hx : 4*t ≤ x.size) (hy : 4*t ≤ y.size) :
    inner x y t = (Int64.ofInt (∑ i ∈ range t, unpack x i * unpack y i)).toInt := by
  have he := USize.toNat_ofNat_of_lt_32 ht
  have h : (USize.ofNat (4*t)).toNat ≤ x.size ∧ (USize.ofNat (4*t)).toNat ≤ y.size :=
    ⟨he.trans_le hx,he.trans_le hy⟩
  unfold inner
  dsimp only
  rw [dif_pos h,sliced_eq x y t _ _ he,Int64.zero_add]

lemma inner_eq (x y : Row) (t : ℕ) (ht : 4*t < 4294967296)
    (hx : 4*t ≤ x.size) (hy : 4*t ≤ y.size)
    (hb : |∑ i ∈ range t, unpack x i * unpack y i| ≤ limit) :
    inner x y t = ∑ i ∈ range t, unpack x i * unpack y i := by
  rw [inner_mod x y t ht hx hy]
  rw [abs_le,limit] at hb
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

lemma squares_eq (x : Row) (n : ℕ) :
    squares x n = ∑ t ∈ range n, (unpack x t)^2 := by
  simp only [squares,accumulate_eq,zero_add,sq]

lemma prefix_budget {x : Row} {t n : ℕ} (ht : t ≤ n) (hx : squares x n ≤ limit) :
    (∑ r ∈ range t, (unpack x r)^2) ≤ limit := by
  rw [squares_eq] at hx
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono ht)
    (fun _ _ _ => sq_nonneg _)) hx

end Erdos176.Goss.Pivots.Packed
