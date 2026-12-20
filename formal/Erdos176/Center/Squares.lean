import Erdos176.Center.Strips

/-! The first and second moments of the centered column. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b : ℕ}

lemma mag_sum (j : ℕ) (f : ℕ → ℤ) (hb : b<k+1) :
    (∑ r ∈ range (height k j), magnitude k j f (cell k j b r))=spread k j f b := by
  simp only [magnitude,cell_index hb,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul]
  unfold spread column
  ring

lemma spread_pos (hs : Period.Signs f) (j : ℕ) (hb : b<k+1) :
    0 ≤ spread k j f b := by
  rw [← mag_sum j f hb]
  exact sum_nonneg (fun _ _ => magnitude_nonneg hs _ _ _)

lemma var_pos (hs : Period.Signs f) (k j : ℕ) : 0 ≤ variance k j f :=
  sum_nonneg (fun _ hb => spread_pos hs _ (mem_range.mp hb))

lemma contrast_sum (j : ℕ) (f : ℕ → ℤ) (hb : b<k+1) :
    (∑ r ∈ range (height k j), contrast k j f (cell k j b r))=0 := by
  simp only [contrast,cell_index hb,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum]
  unfold column
  ring

lemma contrast_sq (hs : Period.Signs f) (j : ℕ) (hb : b<k+1) :
    (∑ r ∈ range (height k j), contrast k j f (cell k j b r)^2)=
      (height k j:ℤ)*spread k j f b := by
  have he (r : ℕ) : contrast k j f (cell k j b r)^2=
      (height k j:ℤ)*magnitude k j f (cell k j b r) -
        column k j f b*contrast k j f (cell k j b r) := by
    rw [contrast,magnitude,cell_index hb]
    have hx : atIdx f (cell k j b r)=1 ∨ atIdx f (cell k j b r)= -1 := hs _
    rcases hx with h|h <;> rw [h] <;> ring
  simp_rw [he,sum_sub_distrib,← mul_sum,mag_sum j f hb,contrast_sum j f hb,mul_zero,sub_zero]

lemma var_zero (k : ℕ) (hk : 1≤k) (f : ℕ → ℤ) :
    variance k 0 f=∑ b ∈ range (k+1), loss k f b := by
  apply sum_congr rfl
  intro b _
  have hx : column k 0 f b=ap (k-1) f b (k+1) := by
    simp only [column,height,mul_zero,tsub_zero,ap]
    apply sum_congr rfl
    intro r _
    have := show cell k 0 b r=((b+r*(k+1):ℕ):ℤ) by unfold cell;push_cast;ring
    rw [atIdx,this,Int.toNat_natCast]
  rw [spread,loss,hx,height_int (by omega : 2*0<k)]
  norm_num

end Erdos176.Center
