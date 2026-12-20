import Erdos176.Center.Bound

/-!
Outside a strip, replace every sign by its prediction. The old full-column
counts applied to this function count exactly the errors still in the strip.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

def mask (k j : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (x : ℕ) :=
  if j*(k+1) ≤ x ∧ x < (k-1-j)*(k+1) then f x else w x

lemma mask_sign (hw : binary w) (hf : Period.Signs f) : Period.Signs (mask k j w f) := by
  intro x
  unfold mask
  split
  · exact hf x
  · exact hw _

lemma mask_at (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (j r : ℕ) {b : ℕ} (hb : b<k+1) :
    mask k j w f (b+r*(k+1)) =
      if j ≤ r ∧ r < k-1-j then f (b+r*(k+1)) else w b := by
  have he (a : ℕ) : a*(k+1) ≤ b+r*(k+1) ↔ a ≤ r := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! hlt
      have hh := Nat.mul_le_mul_right (k+1) (show r+1 ≤ a by omega)
      rw [Nat.succ_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right (k+1) h
      omega
  have ht : b+r*(k+1) < (k-1-j)*(k+1) ↔ r < k-1-j :=
    by rw [← not_le,he,not_le]
  have hc : ((b+r*(k+1):ℕ):ZMod (k+1)) = (b:ZMod (k+1)) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  simp only [mask,he,ht,hc]

lemma column_cell (k j b r : ℕ) (f : ℕ → ℤ) :
    atIdx f (Center.cell k j b r) = f (b+(j+r)*(k+1)) := by
  have he : Center.cell k j b r=((b+(j+r)*(k+1):ℕ):ℤ) := by unfold Center.cell; push_cast; ring
  rw [atIdx,he,Int.toNat_natCast]

lemma column_full (k b : ℕ) (f : ℕ → ℤ) : column k 0 f b = col k f b := by
  simp only [Center.column,column_cell,height,mul_zero,tsub_zero,col,ap,zero_add]

lemma col_mask (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (hj : 2*j < k)
    {b : ℕ} (hb : b < k+1) :
    col k (mask k j w f) b = column k j f b + 2*j*w b := by
  have he : k-1 = j+height k j+j := by unfold height; omega
  have h1 : (∑ r ∈ range j, mask k j w f (b+r*(k+1))) = ∑ _ ∈ range j, w b := by
    refine sum_congr rfl fun r hr => ?_
    rw [mask_at _ _ _ _ hb,if_neg (by have := mem_range.mp hr; omega)]
  have h2 : (∑ r ∈ range (height k j), mask k j w f (b+(j+r)*(k+1))) =
      column k j f b := by
    refine sum_congr rfl fun r hr => ?_
    rw [mask_at _ _ _ _ hb,column_cell,if_pos (by have := mem_range.mp hr; omega)]
  have h3 : (∑ r ∈ range j, mask k j w f (b+(j+height k j+r)*(k+1))) =
      ∑ _ ∈ range j, w b := by
    refine sum_congr rfl fun r _ => ?_
    rw [mask_at _ _ _ _ hb,if_neg (by omega)]
  rw [col,ap,he,sum_range_add,sum_range_add,h1,h2,h3,sum_const,card_range,nsmul_eq_mul]
  ring

lemma misses_in (hw : binary w) (hf : Period.Signs f) (hj : 2*j < k)
    {b : ℕ} (hb : b < k+1) :
    2*misses k w (mask k j w f) b = (height k j:ℤ)-w b*column k j f b := by
  rw [misses_eq (mask_sign hw hf) hw (by omega),col_mask _ _ hj hb,height_int hj]
  rcases hw b with h|h <;> rw [h] <;> ring

lemma fewer (k j b : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :
    misses k w (mask k j w f) b ≤ misses k w f b := by
  apply sum_le_sum
  intro r _
  unfold discrepancy mask
  split
  · exact le_rfl
  · simpa only [gap,if_true] using (gap_bounds (f (r*(k+1)+b)) (w (r*(k+1)+b : ℕ))).1

lemma fewer_lower (hw : binary w) (hf : Period.Signs f) (hj : 2*j < k)
    {b : ℕ} (hb : b < k+1) :
    misses k w f b ≤ misses k w (mask k j w f) b + 2*j := by
  have het : |column k j f b - column k 0 f b| ≤ 2*(j:ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := abs_le.mp (ih (by omega))
      rw [shorten hj f b] at hh
      rcases at_sign hf (Center.cell k j b 0) with h|h <;>
        rcases at_sign hf (Center.cell k j b (height k (j+1)+1)) with g|g <;>
        rw [h,g] at hh <;> rw [abs_le] <;> omega
  rw [column_full,abs_le] at het
  have hm := misses_in hw hf hj hb
  rw [height_int hj] at hm
  have hn := misses_eq hf hw (by omega) b
  rcases hw b with h|h <;> rw [h] at hm hn <;> simp only [one_mul,neg_mul] at hm hn <;> omega

end Erdos176.Interior
