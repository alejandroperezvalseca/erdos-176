import Erdos176.Goss.Pivots

/-!
The two blocks computed in Section 4. We add and subtract coordinates
without dividing by two, so all input and output vectors remain integral.
-/
namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

def flip (z i : ℕ) := 2*z-i

def Centrosymmetric (z : ℕ) (G : Block) : Prop :=
  ∀ i ≤ 2*z, ∀ j ≤ 2*z, G (flip z i) (flip z j) = G i j

def plus (z : ℕ) (G : Block) : Block := fun i j =>
  if i = z ∨ j = z then 2 * G i j else G i j + G i (flip z j)

def minus (z : ℕ) (G : Block) : Block := fun i j => G i j - G i (flip z j)

def evenPart (z : ℕ) (x : ℕ → ℤ) (i : ℕ) :=
  if i = z then x z else x i + x (flip z i)

def oddPart (z : ℕ) (x : ℕ → ℤ) (i : ℕ) := x i - x (flip z i)

lemma reverse_sum (m : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range m, f (m-1-i)) = ∑ i ∈ range m, f i := by
  refine sum_bij' (fun i _ => m-1-i) (fun i _ => m-1-i) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range]; intros; omega
  · simp only [mem_range]; intros; omega
  · simp only [mem_range]; intros; omega
  · simp only [mem_range]; intros; omega
  · exact fun _ _ => rfl

lemma fold_sum (z : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (2*z+1), f i) =
      (∑ i ∈ range z, (f i + f (flip z i))) + f z := by
  have he : (∑ i ∈ range z, f (flip z i)) = ∑ i ∈ range z, f (z+1+i) := by
    rw [← reverse_sum z (fun i => f (z+1+i))]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    unfold flip
    omega
  rw [sum_add_distrib,he,show 2*z+1=z+1+z by omega, sum_range_add, sum_range_succ]
  ring

variable {z : ℕ} {G : Block}

lemma opposite (h : Centrosymmetric z G) (i j : ℕ) (hi : i ≤ 2*z) (hj : j ≤ 2*z) :
    G (flip z i) j = G i (flip z j) := by
  have he := h i hi (flip z j) (Nat.sub_le ..)
  rwa [show flip z (flip z j) = j by unfold flip; omega] at he

/-- Pair both indices away from the middle. -/
lemma four (h : Centrosymmetric z G) (x : ℕ → ℤ) (i j : ℕ)
    (hi : i < z) (hj : j < z) :
    2 * ((G i j * x i * x j + G (flip z i) j * x (flip z i) * x j)
       + (G i (flip z j) * x i * x (flip z j) +
          G (flip z i) (flip z j) * x (flip z i) * x (flip z j))) =
    plus z G i j * evenPart z x i * evenPart z x j +
      minus z G i j * oddPart z x i * oddPart z x j := by
  rw [h i (by omega) j (by omega),opposite h i j (by omega) (by omega)]
  simp only [plus,minus,evenPart,oddPart,if_neg (ne_of_lt hi),if_neg (ne_of_lt hj),
    if_neg (show ¬(i=z ∨ j=z) by omega)]
  ring

/-- The extra center coordinate in the larger block has coefficient two. -/
lemma center_row (h : Centrosymmetric z G) (x : ℕ → ℤ) :
    2 * (∑ j ∈ range (2*z+1), G z j * x z * x j) =
      ∑ j ∈ range (z+1), plus z G z j * evenPart z x z * evenPart z x j := by
  rw [fold_sum, sum_range_succ, mul_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have e := h z (by omega) j (by omega)
    rw [show flip z z = z by unfold flip; omega] at e
    simp [plus,evenPart,ne_of_lt hj,e]
    ring
  simp [plus,evenPart,mul_assoc]

lemma paired_rows (h : Centrosymmetric z G) (x : ℕ → ℤ) (i : ℕ) (hi : i < z) :
    2 * ((∑ j ∈ range (2*z+1), G i j * x i * x j) +
         (∑ j ∈ range (2*z+1), G (flip z i) j * x (flip z i) * x j)) =
      (∑ j ∈ range (z+1), plus z G i j * evenPart z x i * evenPart z x j) +
      (∑ j ∈ range z, minus z G i j * oddPart z x i * oddPart z x j) := by
  rw [← sum_add_distrib,fold_sum,mul_add,mul_sum,sum_range_succ,add_right_comm
    (∑ j ∈ range z, plus z G i j * evenPart z x i * evenPart z x j), ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j hj => four h x i j hi (mem_range.mp hj)
  have e := h i (by omega) z (by omega)
  rw [show flip z z = z by unfold flip; omega] at e
  simp [plus,evenPart,ne_of_lt hi,e]
  ring

theorem reflection (h : Centrosymmetric z G) (x : ℕ → ℤ) :
    2 * value (2*z+1) G x = value (z+1) (plus z G) (evenPart z x) +
      value z (minus z G) (oddPart z x) := by
  unfold value
  conv_rhs => lhs; rw [sum_range_succ]
  rw [fold_sum,mul_add,mul_sum,center_row h x,add_right_comm
    (∑ i ∈ range z, ∑ j ∈ range (z+1), plus z G i j * evenPart z x i * evenPart z x j),
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i hi => paired_rows h x i (mem_range.mp hi)

/-- The two blocks may use different positive integer scales. -/
theorem of_blocks (h : Centrosymmetric z G) {s t : ℤ} {U V : Block}
    (hp : Accepted (z+1) s (plus z G) U) (hm : Accepted z t (minus z G) V)
    (x : ℕ → ℤ) : 0 ≤ value (2*z+1) G x := by
  have H := add_nonneg (nonnegative hp (evenPart z x)) (nonnegative hm (oddPart z x))
  rw [← reflection h x] at H
  omega

/-- A nonzero middle site suffices for strict positivity, even when the
antisymmetric part of the input vanishes. -/
theorem strict_of_blocks (h : Centrosymmetric z G) {s t : ℤ} {U V : Block}
    (hp : Accepted (z+1) s (plus z G) U) (hm : Accepted z t (minus z G) V)
    (x : ℕ → ℤ) (hx : x z ≠ 0) : 0 < value (2*z+1) G x := by
  have H := add_pos_of_pos_of_nonneg
    (positive hp (evenPart z x) ⟨z,by omega,by simpa [evenPart] using hx⟩)
    (nonnegative hm (oddPart z x))
  rw [← reflection h x] at H
  omega

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.of_blocks
#print axioms Erdos176.Goss.Pivots.strict_of_blocks
