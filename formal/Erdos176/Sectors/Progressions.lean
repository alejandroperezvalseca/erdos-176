import Erdos176.Sectors.Prediction

/-! Sum the contributions from disjoint blocks in one residue class. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

lemma cut (hf : ∀ i, 0 ≤ f i) (hL : i+L ≤ M) :
    ap L f (b+i*D) D ≤ ap M f b D := by
  have hn (r t : ℕ) : 0 ≤ ∑ u ∈ range r, f (b+(t+u)*D) :=
    sum_nonneg fun _ _ => hf _
  have hx : 0 ≤ ∑ u ∈ range i, f (b+u*D) := sum_nonneg fun _ _ => hf _
  have he : ap L f (b+i*D) D = ∑ u ∈ range L, f (b+(i+u)*D) := by
    refine sum_congr rfl fun u _ => ?_
    rw [add_mul,add_assoc]
  rw [he,ap,show M=i+L+(M-(i+L)) by omega,sum_range_add,sum_range_add]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hx) (hn _ _)

lemma residue (safe : Safe (k^2) k f) (hw : binary w) (hp : r*D=k+1) (hr : r%2=1)
    (hb : b<D) (hL : 2*j+L*D ≤ k-1) :
    (L:ℤ)*(D-2:ℤ) ≤ 2*ap ((k-1)*r) (discrepancy w (mask k j w f)) b D := by
  let F := discrepancy w (mask k j w f)
  have hc : j*r+L*(k+1) ≤ (k-1)*r := by
    rw [← hp,show j*r+L*(r*D)=(j+L*D)*r by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu := cut (fun i => (gap_bounds _ _).1 : ∀ i, 0 ≤ F i) hc (b:=b) (D:=D)
  have hx (t : ℕ) (ht : t ∈ range L) :
      (D:ℤ)-2 ≤ 2*ap (k+1) F (b+j*r*D+t*(k+1)*D) D := by
    have hz := Nat.mul_le_mul_right D (show t+1 ≤ L from mem_range.mp ht)
    have hm := Nat.mul_le_mul_right (k+1) (show j+(t+1)*D ≤ k-1-j by omega)
    rw [show (j+(t+1)*D)*(k+1)=j*r*D+t*(k+1)*D+k*D+D by rw [mul_assoc j r D,hp];ring] at hm
    have hh : j*r*D=j*(k+1) := by rw [mul_assoc,hp]
    exact block safe hw hp hr (by omega) (by omega) (by omega)
  have hs := sum_le_sum hx
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,← Stability.decompose] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hu (by decide))

end Erdos176.Sectors
