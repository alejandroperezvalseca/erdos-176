import Erdos176.Coupling.Sum

/-! Removing two rows retains at least half the loss of variance in the surviving weights. -/
namespace Erdos176.Coupling
open Finset Four Stability Cycle Center Smooth
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma weight_sub (hs : Period.Signs f) (hj : 2*j<k) (x : ℤ) :
    magnitude k 0 f x ≤ magnitude k j f x+4*j := by
  have hh := abs_le.mp (move_column hs hj (index k x))
  simp only [magnitude,height_int (by omega : 2*0<k),height_int hj,Nat.cast_zero]
  rcases at_sign hs x with h|h <;> rw [h] <;> linarith only [hh]

lemma weight_column (hj : 2*j<k) (hb : b<k+1) (f : ℕ → ℤ) :
    spread k 0 f b+spread k j f b-4*(j:ℤ)^2 ≤
      2*∑ r ∈ range (height k j), magnitude k 0 f (Center.cell k j b r) := by
  have he : (∑ r ∈ range (height k j), magnitude k 0 f (Center.cell k j b r)) =
      (height k j:ℤ)*height k 0-column k j f b*column k 0 f b := by
    simp only [magnitude,cell_index hb,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul]
    rfl
  rw [he]
  simp only [spread,height_int (by omega : 2*0<k),height_int hj,Nat.cast_zero]
  linarith only [sq_nonneg (column k 0 f b-column k j f b)]

lemma weight_floor (hj : 2*j<k) (f : ℕ → ℤ) :
    variance k 0 f+variance k j f-4*(j:ℤ)^2*((k:ℤ)+1) ≤
      2*∑ x ∈ strip k j, magnitude k 0 f x := by
  have he := sum_le_sum (s:=range (k+1)) (fun _ hb => weight_column hj (mem_range.mp hb) f)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,
    Nat.cast_one,← mul_sum] at he
  rw [Smooth.strip,cells,variance,variance,mul_comm (4*(j:ℤ)^2)]
  exact he

lemma sub_core (k j : ℕ) : strip k j ⊆ strip k 0 := by
  intro x hx
  obtain ⟨hu,hl,hr⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨hu, ?_⟩
  have hh : (0:ℤ) ≤ j*((k:ℤ)+1) := by positivity
  simp only [core,Nat.cast_zero,zero_mul,sub_zero]
  constructor <;> linarith only [hl,hr,hh]

lemma counted (hs : Period.Signs f) (hk : 1 ≤ k) :
    bracket k (test k 0 f) (zsum k f) =
      ∑ x ∈ strip k 0, magnitude k 0 f x*Center.count k f x := by
  rw [probe_value hk (Nat.zero_le k)]
  refine sum_congr rfl fun x hx => ?_
  rw [contrast_eq hs,count_eq hk (core_in (mem_filter.mp hx).2)]
  ring

end Erdos176.Coupling
