import Erdos176.Smooth.Rows
import Erdos176.Mirror.Rim

/-! Squared norm and mass of the errors. Only the last position is outside the complete columns. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def edge (k : ℕ) := (k:ℤ)^2-1

lemma cells (F : ℤ → ℤ) (k j : ℕ) :
    (∑ x ∈ (square k).filter (fun x => core k j x), F x) =
    ∑ b ∈ range (k+1), ∑ t ∈ range (height k j), F (Center.cell k j b t) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun u _ => Center.cell k j u.1 u.2) ?_ ?_ ?_ ?_
  · rintro ⟨b,t⟩ h
    simp only [mem_product,mem_range] at h
    have hc := cell_core h.1 h.2
    exact mem_filter.mpr ⟨mem_Ico.mpr (core_in hc),hc⟩
  · rintro ⟨b,t⟩ h ⟨b',t'⟩ h' he
    simp only [mem_product,mem_range] at h h'
    have hb := congrArg (index k) he
    dsimp only at he hb
    rw [cell_index h.1,cell_index h'.1] at hb
    subst b'
    rw [cell_inj k j b he]
  · intro x hx
    obtain ⟨b,hb,t,ht,he⟩ := core_cell (mem_filter.mp hx).2
    exact ⟨(b,t),mem_product.mpr ⟨hb,ht⟩,he.symm⟩
  · exact fun _ _ => rfl

lemma last_one (hk : 1 ≤ k) :
    (square k).filter (fun x => ¬core k 0 x) = {edge k} := by
  ext x
  have hn : (1:ℤ) ≤ k := by omega
  have hs : (1:ℤ) ≤ (k:ℤ)^2 := by nlinarith
  simp only [mem_filter,square,mem_Ico,core,edge,Nat.cast_zero,zero_mul,sub_zero,
    show ((k:ℤ)-1)*(k+1)=(k:ℤ)^2-1 by ring,mem_singleton]
  omega

lemma sum_sites (hk : 1 ≤ k) (F : ℤ → ℤ) :
    (∑ x ∈ square k, F x) =
      (∑ b ∈ range (k+1), ∑ t ∈ range (height k 0), F (Center.cell k 0 b t))+F (edge k) := by
  rw [← sum_filter_add_sum_filter_not (square k) (fun x => core k 0 x) F,
    last_one hk,sum_singleton,cells]

lemma magnitude_bound (hs : Period.Signs f) (k j : ℕ) (x : ℤ) :
    |contrast k j f x| ≤ 2*(height k j:ℤ) := by
  have hh := abs_le.mp (column_bound hs k j (index k x))
  rw [contrast_abs hs,magnitude]
  rcases at_sign hs x with h|h <;> rw [h] <;> linarith

lemma error_sq (hs : Period.Signs f) (hk : 1 ≤ k) :
    (∑ x ∈ square k, (contrast k 0 f x)^2) ≤
      ((k:ℤ)-1)*variance k 0 f+4*((k:ℤ)-1)^2 := by
  rw [sum_sites hk]
  have hw (b : ℕ) (hb : b ∈ range (k+1)) := contrast_sq hs 0 (mem_range.mp hb)
  rw [sum_congr rfl hw,← mul_sum,height_int (by omega : 2*0<k)]
  have he := magnitude_bound hs k 0 (edge k)
  rw [height_int (by omega : 2*0<k)] at he
  simp only [Nat.cast_zero,mul_zero,sub_zero,variance] at he ⊢
  gcongr
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  linarith only [hh]

lemma diff_eq (hk : 1 ≤ k) (f : ℕ → ℤ) (x : ℤ) :
    contrast k 0 f x = ((k:ℤ)-1)*atIdx f x-V k f x := by
  simp only [contrast,V,index,height_int (by omega : 2*0<k),Nat.cast_zero,mul_zero,sub_zero]

end Erdos176.Smooth
