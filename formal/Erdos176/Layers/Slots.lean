import Erdos176.Layers.Coefficients

/-! An upper bound for the sum of step counts in one column, using both directions. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {s n a c g H : ℕ}

def places (i r g H l : ℕ) := (range i).filter (fun t => r*l+g*t < H)

lemma count_places (hr : 0 < r) (s i g H a : ℕ) :
    (∑ l ∈ range s, (places i r g H (a+l)).card) ≤
      ∑ t ∈ range i, ((H+r-1-g*t)/r-a) := by
  have he (l : ℕ) : (places i r g H (a+l)).card =
      ∑ t ∈ range i, if r*(a+l)+g*t < H then (1:ℕ) else 0 := by
    simp [places]
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← card_range ((H+r-1-g*t)/r-a)]
  apply card_le_card
  intro l hl
  have hx := (mem_filter.mp hl).2
  have ht : a+l+1 ≤ (H+r-1-g*t)/r := by
    rw [Nat.le_div_iff_mul_le hr,Nat.mul_comm, Nat.mul_add r (a+l),Nat.mul_one]
    omega
  rw [mem_range]
  omega

lemma sum_reverse (s : ℕ) (G : ℕ → ℕ) :
    (∑ l ∈ range s, G (s-1-l)) = ∑ l ∈ range s, G l := by
  refine sum_bij (fun l _ => s-1-l) ?_ ?_ ?_ ?_
  · intro l hl
    have := mem_range.mp hl
    exact mem_range.mpr (show s-1-l<s by omega)
  · intro l hl m hm h
    have h1 := mem_range.mp hl
    have h2 := mem_range.mp hm
    change s-1-l=s-1-m at h
    omega
  · intro m hm
    have := mem_range.mp hm
    refine ⟨s-1-m,mem_range.mpr (by omega),?_⟩
    change s-1-(s-1-m)=m
    omega
  · intro l _
    rfl

lemma two_ends (hr : 0 < r) {Z : ℕ → Finset ℤ}
    (ht : ∀ l ∈ range s, ∃ U V : ℕ → ℤ, Z l ⊆
      (places i r g H (a+l)).image U ∪ (places i r g H (a+(s-1-l))).image V) :
    (∑ l ∈ range s, (Z l).card) ≤ slots i r g a H := by
  let G (l : ℕ) := (places i r g H (a+l)).card
  have he (l : ℕ) (hl : l ∈ range s) : (Z l).card ≤ G l + G (s-1-l) := by
    obtain ⟨U,V,h⟩ := ht l hl
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_reverse,← two_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left 2 (count_places hr s i g H a))

end Erdos176.Layers
