import Erdos176.Linear.Mixed
import Erdos176.Linear.Counting

/-! Two mixed entries of one column at distance (k+1)d charge at most two sums. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def lineMass (R : Finset (ZMod k)) (f : ℕ → ℤ) (d : ℕ) :=
  ∑ a ∈ range (width k d), toll R f a d

lemma supported (R : Finset (ZMod k)) (f : ℕ → ℤ) (hd : d≤k)
    (ht : toll R f a d ≠ 0) : a<width k d := by
  by_contra! h
  have hh := width_eq (k:=k) d hd
  have hl : size k ≤ k^2 := by rw [size,sq];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have he : ¬ (0<d ∧ a+k*d<size k) := by omega
  simp [toll,Z,he] at ht

lemma charge_shift (R : Finset (ZMod k)) (f : ℕ → ℤ) (hd : d≤k) (t n : ℕ) :
    (∑ a ∈ range n, toll R f (a+t) d) ≤ lineMass R f d :=
  image_bound (range n) (range (width k d)) (fun a => a+t) (fun x => toll R f x d)
    (fun _ => toll_pos _ _ _ _) (fun _ _ _ _ hh => Nat.add_right_cancel hh)
    (fun _ _ hu => mem_range.mpr (supported _ _ hd hu))

def fee (R : Finset (ZMod k)) (f : ℕ → ℤ) (a d : ℕ) :=
  toll R f a d + toll R f (a+d) d

lemma fee_pos (R : Finset (ZMod k)) (f : ℕ → ℤ) (a d : ℕ) :
    0 ≤ fee R f a d := add_nonneg (toll_pos _ _ _ _) (toll_pos _ _ _ _)

lemma fee_total (R : Finset (ZMod k)) (f : ℕ → ℤ) :
    (∑ b ∈ range (k+1), ∑ i ∈ range k, ∑ j ∈ range k,
      if i<j then fee R f (b+i*(k+1)) (j-i) else 0) ≤ 2*mass R f := by
  have he (b : ℕ) :
      (∑ i ∈ range k, ∑ j ∈ range k, if i<j then fee R f (b+i*(k+1)) (j-i) else 0) =
        ∑ t ∈ range (k-1), ∑ i ∈ range (k-(t+1)), fee R f (b+i*(k+1)) (t+1) := by
    simpa only [Nat.add_sub_cancel_left] using
      (slice (fun i j => fee R f (b+i*(k+1)) (j-i)) k).symm
  simp_rw [he]
  rw [sum_comm]
  change _ ≤ 2*∑ t ∈ range (k-1), lineMass R f (t+1)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hd : t+1≤k := by rw [mem_range] at ht;omega
  rw [column_sums (k-(t+1)) (k+1) (fun a => fee R f a (t+1)),two_mul]
  simp only [fee,sum_add_distrib]
  exact add_le_add (by simpa only [add_zero] using charge_shift R f hd 0 ((k-(t+1))*(k+1))) (charge_shift R f hd (t+1) _)

lemma fee_covers (R : Finset (ZMod k)) (hf : Period.Signs f)
    (hx : (a:ZMod k) ∈ R) (hy : ((a+(k+1)*d:ℕ):ZMod k) ∈ R)
    (hd : 0<d) (ha : a+(k+1)*d<size k) :
    2*gap (f a) (f (a+(k+1)*d)) ≤ fee R f a d := by
  have ht : ((a+d:ℕ):ZMod k) ∈ R := by
    rwa [Nat.succ_mul,add_comm (k*d),← add_assoc,mul_comm k d,cast_col] at hy
  rw [Nat.succ_mul] at ha
  have h0 : 0<d ∧ a+k*d<size k := by omega
  have h1 : 0<d ∧ a+d+k*d<size k := by omega
  rw [fee,toll,if_pos hx,toll,if_pos ht,Z,if_pos h0,Z,if_pos h1,← gap_abs (hf _) (hf _)]
  rw [show f a-f (a+(k+1)*d)=ap (k+1) f a d-ap (k+1) f (a+d) d by
    linarith only [Period.step_move (k+1) a d f]]
  exact abs_sub _ _

lemma inside (hk : 2≤k) (hb : b<k+1) (hj : j<k-2) :
    b+j*(k+1) < size k := by
  have hu := Nat.mul_le_mul_right (k+1) (show j+1≤k-2 from hj)
  have hh := size_add (k:=k) (by omega)
  rw [Nat.succ_mul,Nat.sub_mul,mul_add k k 1,mul_one] at hu
  rw [sq] at hh
  omega

end Erdos176.Linear
