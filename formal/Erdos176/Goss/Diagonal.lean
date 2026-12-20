import Erdos176.Goss.Criterion

/-!
The diagonal and the two choices of progression weights used in the paper.
All parameters are computed directly from the odd length.
-/
namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

lemma level_sum (n b : ℕ) (hb : 2*b ≤ n) :
    (∑ i ∈ range n, if b ≤ i ∧ i < n-b then (1:ℤ) else 0) = (n:ℤ) - 2*b := by
  let f (i : ℕ) := if b ≤ i ∧ i < n-b then (1:ℤ) else 0
  have lo : (∑ i ∈ range b, f i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact if_neg (by omega)
  have mid : (∑ i ∈ range (n-2*b), f (b+i)) = ∑ _ ∈ range (n-2*b), (1:ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact if_pos (by omega)
  have hi : (∑ i ∈ range b, f (b+(n-2*b)+i)) = 0 := by
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)
  change (∑ i ∈ range n, f i) = _
  conv_lhs => arg 1; rw [show n = b+(n-2*b)+b by omega]
  rw [sum_range_add,sum_range_add,lo,mid,hi,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hb]
  push_cast
  ring

lemma cap_sum (n b : ℕ) (hb : 2*b ≤ n+2) :
    (∑ i ∈ range n, ((min b (min (i+1) (n-i)) : ℕ) : ℤ)) =
      (b:ℤ) * ((n:ℤ)+1-b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he (i : ℕ) :
        ((min (b+1) (min (i+1) (n-i)) : ℕ) : ℤ) =
          ((min b (min (i+1) (n-i)) : ℕ) : ℤ) +
            if b ≤ i ∧ i < n-b then (1:ℤ) else 0 := by
      split_ifs <;> omega
    simp_rw [he]
    rw [sum_add_distrib,ih (by omega), level_sum n b (by omega)]
    push_cast
    ring

lemma spaced_sum (n r h : ℕ) (hh : 0 < h) (he : n = r*h+1) (c : ℤ) :
    (∑ i ∈ range n, if h ∣ i then c else 0) = ((r:ℤ)+1)*c := by
  rw [← sum_filter]
  have hs : (∑ i ∈ (range n).filter (fun i => h ∣ i), c) = ∑ _ ∈ range (r+1), c := by
    refine sum_bij' (fun i _ => i/h) (fun j _ => j*h) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      rw [mem_range, Nat.div_lt_iff_lt_mul hh, Nat.succ_mul]
      omega
    · intro j hj
      change j*h ∈ (range n).filter (fun i => h ∣ i)
      have hu := Nat.mul_le_mul_right h (show j ≤ r by rw [mem_range] at hj; omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_left _ _⟩
    · intro i hi
      exact Nat.div_mul_cancel (mem_filter.mp hi).2
    · exact fun j _ => Nat.mul_div_cancel j hh
    · exact fun _ _ => rfl
  rw [hs,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma half_period {k : ℕ} (hk : 1 ≤ k) (ho : k%2=1) :
    k^2 = (2*k-2)*((k+1)/2)+1 := by
  rw [show 2*k-2=(k-1)*2 by omega, Nat.mul_assoc,show 2*((k+1)/2)=k+1 by omega]
  exact (last_start hk).symm

def shape (k b e : ℕ) (c : ℤ) (i : ℕ) : ℤ :=
  ((min b (min (i+1+e) (k^2-i+e)) : ℕ) : ℤ) + if (k+1)/2 ∣ i then c else 0

lemma shape_flip {k z : ℕ} (hk : 1 ≤ k) (ho : k%2 = 1) (hz : k^2 = 2*z+1)
    (b e : ℕ) (c : ℤ) (i : ℕ) (hi : i ≤ 2*z) :
    shape k b e c (flip z i) = shape k b e c i := by
  have h : (k+1)/2 ∣ 2*z := by
    rw [show 2*z=(2*k-2)*((k+1)/2) by have := half_period hk ho; omega]
    exact dvd_mul_left _ _
  unfold shape flip
  have hc := Nat.dvd_sub_iff_right hi h
  simp only [hc]
  omega

lemma shape_sum {k : ℕ} (hk : 1 ≤ k) (ho : k%2 = 1) (b : ℕ)
    (hb : 2*b ≤ k^2+2) (c : ℤ) :
    (∑ i ∈ range (k^2), shape k b 0 c i) =
      (b:ℤ) * ((k:ℤ)^2+1-b) + (2*(k:ℤ)-1)*c := by
  simp only [shape,Nat.add_zero,sum_add_distrib]
  rw [cap_sum _ _ hb,spaced_sum _ _ _ (by omega) (half_period hk ho),
    Nat.cast_sub (by omega : 2 ≤ 2*k)]
  push_cast
  ring

/-- The constants match the entries of the table in Section 3, followed by
the first and second choices of weights. -/
def cutoff (k : ℕ) :=
  if k=3 then 5 else if k=5 then 10 else if k=7 then 18 else
  if k=9 then 10 else if k<185 then k-1 else k-2

def offset (k : ℕ) := if k=7 ∨ k=9 then 1 else 0

def extra (k : ℕ) : ℤ :=
  if k=3 ∨ k=5 then 3 else if k=7 then 13 else if k=9 then 7 else
  if k<185 then k else (3*(k:ℤ)-1)/2

def terminal (k : ℕ) : ℤ :=
  if k=3 ∨ k=5 then 2 else if k=7 ∨ k=9 then 4 else
  if k<185 then (k:ℤ)-3 else (3*(k:ℤ)-13)/2

def raw (k : ℕ) := shape k (cutoff k) (offset k) (extra k)

def mult (k : ℕ) : ℤ := if k < 11 then ∑ i ∈ range (k^2), raw k i else 1

def diagScale (k : ℕ) : ℤ := if k < 11 then 2 * totalSteps k + terminal k else 1

def matrix (k : ℕ) : Block :=
  weighted k (2 * mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)

lemma mult_nonneg (k : ℕ) : 0 ≤ mult k := by
  unfold mult
  split_ifs
  · apply sum_nonneg
    intro i _
    unfold raw shape extra
    split_ifs <;> omega
  decide

lemma raw_mass {k : ℕ} (hk : 11 ≤ k) (ho : k%2=1) :
    (∑ i ∈ range (k^2), raw k i) = 2 * totalSteps k + terminal k + 1 := by
  have hh : 2*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have he : 2 * totalSteps k = (k:ℤ)^3 + k := Goss.budget k (by omega)
  have h3 : k ≠ 3 := by omega
  have h5 : k ≠ 5 := by omega
  have h7 : k ≠ 7 := by omega
  have h9 : k ≠ 9 := by omega
  rw [he]
  by_cases hs : k < 185
  · simp only [raw,cutoff,offset,extra,terminal,h3,h5,h7,h9,hs,or_self,if_true,if_false]
    rw [shape_sum (by omega) ho (k-1) (by omega), Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  simp only [raw,cutoff,offset,extra,terminal,h3,h5,h7,h9,hs,or_self,if_false]
  rw [shape_sum (by omega) ho (k-2) (by omega), Nat.cast_sub (by omega : 2 ≤ k)]
  push_cast
  have h1 : 2*((3*(k:ℤ)-1)/2)=3*(k:ℤ)-1 := by omega
  have h2 : 2*((3*(k:ℤ)-13)/2)=3*(k:ℤ)-13 := by omega
  linarith only [h1,h2,congrArg (fun t : ℤ => t*k) h1]

lemma matrix_mass {k : ℕ} (ho : k%2=1) :
    2 * mult k * totalSteps k + terminal k * mult k ≤
      ∑ i ∈ range (k^2), diagScale k * raw k i := by
  rw [← mul_sum]
  by_cases hs : k < 11
  · simp only [mult,diagScale,hs,if_true]
    exact le_of_eq (by ring)
  simp only [mult,diagScale,hs,if_false,mul_one,one_mul]
  rw [raw_mass (by omega) ho]
  omega

/-- Sufficient condition at any odd length. The remaining hypothesis is
precisely the existence of successful integer factors for the two blocks. -/
theorem of_matrix {k : ℕ} (hk : 3 ≤ k) (ho : k%2=1)
    (certificate : Certified (k^2/2) (matrix k)) : ForcesTwo (k^2) k := by
  have hmod : k^2%2 = 1 := by rw [Nat.pow_mod,ho]
  have hz : k^2 = 2*(k^2/2)+1 := by omega
  have hw : 0 ≤ terminal k := by unfold terminal; split_ifs <;> omega
  refine of_certificate (by omega) hz _ _ (mul_nonneg (by decide) (mult_nonneg k))
    (mul_nonneg hw (mult_nonneg k)) _ ?_ (matrix_mass ho) certificate
  intro i hi
  unfold raw
  rw [shape_flip (by omega) ho hz _ _ _ i hi]

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.of_matrix
