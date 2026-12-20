import Erdos176.Kernel
import Mathlib.Data.Nat.Sqrt

/-!
The integer elimination in Section 4 of the paper. All indices start at zero.
We use integer vectors, which suffice for the application to signs.
The hypotheses describe a successful run on one scaled reflection block.
-/

namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 550000

abbrev Block := ℕ → ℕ → ℤ

def value (n : ℕ) (A : Block) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n, A i j * x i * x j

/-- Signed division with the same tie rule as the C++ implementation. -/
def nearest (x d : ℤ) : ℤ :=
  x.tdiv d + (if 2 * x.tmod d > d then 1 else 0)
    - (if 2 * x.tmod d < -d then 1 else 0)

lemma error (x d : ℤ) (hd : 0 < d) :
    2 * |x - d * nearest x d| ≤ d := by
  have ha := Int.tmod_lt_of_pos x hd
  have hb := Int.lt_tmod_of_pos x hd
  have hc := Int.tmod_def x d
  rcases le_or_gt 0 (x - d * nearest x d) with hp | hp
  · rw [abs_of_nonneg hp]
    unfold nearest
    split_ifs <;> simp only [mul_add,mul_sub,mul_one,mul_zero] <;> omega
  rw [abs_of_neg hp]
  unfold nearest
  split_ifs <;> simp only [mul_add,mul_sub,mul_one,mul_zero] <;> omega

def radius : ℤ := 2^30
def reserve (n : ℕ) : ℤ := ((n : ℤ) - 1) * radius + 1
def pivot (a : ℤ) : ℤ := Nat.sqrt a.toNat

lemma pivot_bounds (a : ℤ) (ha : 0 < a) (hs : a < 2^62) :
    0 < pivot a ∧ pivot a < 2 * radius ∧ pivot a * pivot a ≤ a := by
  have hpos := (Nat.sqrt_pos (n := a.toNat)).2 (by omega)
  have hlt : Nat.sqrt a.toNat < 2^31 := (Nat.sqrt_lt').2 (by omega)
  have hmul := Nat.sqrt_le a.toNat
  have hz : ((Nat.sqrt a.toNat * Nat.sqrt a.toNat : ℕ) : ℤ) ≤ a := by omega
  rw [Nat.cast_mul] at hz
  unfold pivot radius
  exact ⟨by omega, by omega, hz⟩

/-- The diagonal reserve pays for all off-diagonal entries in its row. -/
lemma point (n : ℕ) (R : Block) (i j : ℕ)
    (diag : reserve n ≤ R i i) (other : i ≠ j → |R i j| ≤ radius)
    (x : ℕ → ℤ) :
    (if i = j then 2 * ((n : ℤ) * radius + 1) * (x i)^2 else 0)
      - radius * ((x i)^2 + (x j)^2) ≤ 2 * (R i j * x i * x j) := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    unfold reserve at diag
    linarith only [mul_le_mul_of_nonneg_right diag (sq_nonneg (x i))]
  rw [if_neg h]
  have hi := abs_le.mp (other h)
  have hu : 0 ≤ radius + R i j := by linarith only [hi.1]
  have hv : 0 ≤ radius - R i j := by linarith only [hi.2]
  linarith only [mul_nonneg hu (sq_nonneg (x i + x j)),
    mul_nonneg hv (sq_nonneg (x i - x j))]

lemma dominant (n : ℕ) (R : Block)
    (diag : ∀ i < n, reserve n ≤ R i i)
    (other : ∀ i < n, ∀ j < n, i ≠ j → |R i j| ≤ radius)
    (x : ℕ → ℤ) :
    (∑ i ∈ range n, (x i)^2) ≤ value n R x := by
  have row (i : ℕ) (hi : i ∈ range n) :
      2 * ((n : ℤ) * radius + 1) * (x i)^2 -
        radius * ((n : ℤ) * (x i)^2 + ∑ j ∈ range n, (x j)^2) ≤
          2 * (∑ j ∈ range n, R i j * x i * x j) := by
    have H := sum_le_sum (s := range n)
      (fun j hj => point n R i j (diag i (mem_range.mp hi))
        (other i (mem_range.mp hi) j (mem_range.mp hj)) x)
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at H
    simpa [hi,sum_const,card_range,nsmul_eq_mul] using H
  have H := sum_le_sum row
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
    sum_const,card_range,nsmul_eq_mul, ← mul_sum] at H
  unfold value
  linarith only [H]

/-- Every subtracted row gives a square of an integer linear form. -/
def gram (n : ℕ) (U : Block) : Block :=
  fun i j => ∑ r ∈ range n, U r i * U r j

lemma gram_nonneg (n : ℕ) (U : Block) (x : ℕ → ℤ) : 0 ≤ value n (gram n U) x := by
  have he (r : ℕ) :
      (∑ i ∈ range n, ∑ j ∈ range n, U r i * U r j * x i * x j) =
        (∑ i ∈ range n, U r i * x i)^2 := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  unfold value gram
  simp only [sum_mul]
  simp_rw [show ∀ i, (∑ j ∈ range n, ∑ r ∈ range n, U r i * U r j * x i * x j)
      = ∑ r ∈ range n, ∑ j ∈ range n, U r i * U r j * x i * x j from
        fun i => sum_comm]
  rw [sum_comm]
  simp_rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The upper triangle immediately before processing entry (i,j). -/
def current (s : ℤ) (A U : Block) (i j : ℕ) : ℤ :=
  s * A i j - gram i U i j

/-- An arithmetic specification of the pivot checks, with no machine word sizes. -/
structure Accepted (n : ℕ) (s : ℤ) (A U : Block) : Prop where
  scale : 0 < s
  symm : ∀ i < n, ∀ j < n, A i j = A j i
  triangular : ∀ i < n, ∀ j < i, U i j = 0
  budget : ∀ i < n, 0 < current s A U i i - reserve n ∧
    current s A U i i - reserve n < 2^62
  root : ∀ i < n, U i i = pivot (current s A U i i - reserve n)
  round : ∀ i < n, ∀ j < n, i < j →
    U i j = nearest (current s A U i j) (U i i)

variable {n : ℕ} {s : ℤ} {A U : Block}

def residual (n : ℕ) (s : ℤ) (A U : Block) : Block :=
  fun i j => s * A i j - gram n U i j

lemma freeze (h : Accepted n s A U) (i j : ℕ) (hi : i < n) :
    residual n s A U i j = current s A U i j - U i i * U i j := by
  have he : gram (i+1) U i j = gram n U i j := by
    apply sum_subset (range_mono (show i+1 ≤ n by omega))
    intro r hr hr'
    rw [h.triangular r (mem_range.mp hr) i (by rw [mem_range] at hr'; omega), zero_mul]
  unfold residual current
  rw [← he]
  unfold gram
  rw [sum_range_succ]
  ring

lemma accepted_diag (h : Accepted n s A U) (i : ℕ) (hi : i < n) :
    reserve n ≤ residual n s A U i i := by
  obtain ⟨hl, hh⟩ := h.budget i hi
  rw [freeze h i i hi,h.root i hi]
  linarith only [(pivot_bounds _ hl hh).2.2]

lemma accepted_above (h : Accepted n s A U) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hij : i < j) : |residual n s A U i j| ≤ radius := by
  obtain ⟨hl, hh⟩ := h.budget i hi
  obtain ⟨hd, hr, _⟩ := pivot_bounds _ hl hh
  rw [freeze h i j hi,h.round i hi j hj hij,h.root i hi]
  linarith only [error (current s A U i j) _ hd,hr]

lemma accepted_other (h : Accepted n s A U) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (hij : i ≠ j) : |residual n s A U i j| ≤ radius := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact accepted_above h i j hi hj hlt
  have he : gram n U i j = gram n U j i := sum_congr rfl fun _ _ => mul_comm _ _
  rw [show residual n s A U i j = residual n s A U j i from by
    unfold residual; rw [h.symm i hi j hj, he]]
  exact accepted_above h j i hj hi hgt

/-- A successful elimination dominates the sum of input squares. In particular
the scaled form is strictly positive on any nonzero integer vector. -/
theorem scaled_lower (h : Accepted n s A U) (x : ℕ → ℤ) :
    (∑ i ∈ range n, (x i)^2) ≤ s * value n A x := by
  have he : value n (residual n s A U) x =
      s * value n A x - value n (gram n U) x := by
    unfold value residual
    simp only [sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  have hr := dominant n _ (accepted_diag h) (accepted_other h) x
  rw [he] at hr
  linarith only [hr,gram_nonneg n U x]

theorem nonnegative (h : Accepted n s A U) (x : ℕ → ℤ) : 0 ≤ value n A x := by
  have hl : 0 ≤ ∑ i ∈ range n, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hlt
  exact not_lt_of_ge (hl.trans (scaled_lower h x)) (mul_neg_of_pos_of_neg h.scale hlt)

theorem positive (h : Accepted n s A U) (x : ℕ → ℤ)
    (hx : ∃ i < n, x i ≠ 0) : 0 < value n A x := by
  obtain ⟨i,hi,hu⟩ := hx
  have hl : 0 < ∑ j ∈ range n, (x j)^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu)
      (single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hi))
  by_contra! hn
  exact not_le_of_gt (hl.trans_le (scaled_lower h x)) (mul_nonpos_of_nonneg_of_nonpos h.scale.le hn)

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.scaled_lower
#print axioms Erdos176.Goss.Pivots.positive
