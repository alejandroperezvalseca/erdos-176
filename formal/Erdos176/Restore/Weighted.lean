import Erdos176.Restore.Rows

/-! The omitted rows contribute to both the unweighted and the signed estimates. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

lemma weight_sum (safe : Safe (k^2) k f) (hk : 1 ≤ k) (j : ℕ) (hb : b<k+1) :
    ((height k j:ℤ)-|column k j f b|)*(∑ r ∈ range (height k j), Center.count k f (Center.cell k j b r))+
      ((height k j:ℤ)-|column k j f b|)*(column k j f b*column k 0 f b-2*|column k j f b|)
      ≤ ∑ r ∈ range (height k j), magnitude k j f (Center.cell k j b r)*Center.count k f (Center.cell k j b r) := by
  let V := column k j f b
  let H := column k 0 f b
  let s := (height k j:ℤ)
  let X (r : ℕ) := atIdx f (Center.cell k j b r)
  have he (r : ℕ) (hr : r ∈ range (height k j)) :
      (s-|V|)*Center.count k f (Center.cell k j b r)+(V*H-2*|V|-X r*(|V| *H-2*V)) ≤
        magnitude k j f (Center.cell k j b r)*Center.count k f (Center.cell k j b r) := by
    have hh : -2-X r*H ≤ Center.count k f (Center.cell k j b r) := by
      have hh := count_row safe hk hb (full_cell hb (mem_range.mp hr)).1
      rw [← embed,height_int (by omega : 2*0<k),Nat.cast_zero] at hh
      unfold X H
      linarith only [hh]
    have hX : X r=1 ∨ X r= -1 := safe.sign _
    have hp : 0 ≤ |V|-X r*V := by
      rcases hX with h|h <;> rw [h] <;> linarith [le_abs_self V,neg_le_abs V]
    have hc := mul_le_mul_of_nonneg_left hh hp
    rw [magnitude,cell_index hb]
    change _ ≤ (s-X r*V)*Center.count k f (Center.cell k j b r)
    rcases hX with h|h <;> rw [h] at hc ⊢ <;> linarith only [hc]
  have hh := sum_le_sum he
  have hs : (∑ r ∈ range (height k j), X r)=V := rfl
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_range,hs] at hh
  change (s-|V|)*_+(s-|V|)*(V*H-2*|V|) ≤ _
  unfold s V H at hh ⊢
  linarith only [hh,sq_abs (column k j f b)]

end Erdos176.Restore
