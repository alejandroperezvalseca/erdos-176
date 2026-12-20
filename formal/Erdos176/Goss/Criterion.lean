import Erdos176.Goss.Gram
import Erdos176.Goss.Reduction

/-!
Interface between the integer elimination and the fixed-length discrepancy
problem. Only the two triangular factorizations remain as external data once
the arithmetic conditions on the weights have been discharged.
-/
namespace Erdos176.Goss.Pivots
open Finset
set_option maxHeartbeats 650000

def Certified (z : ℕ) (G : Block) : Prop :=
  ∃ (s t : ℤ) (U V : Block),
    Accepted (z+1) s (plus z G) U ∧ Accepted z t (minus z G) V

def totalSteps (k : ℕ) : ℤ :=
  ∑ d ∈ range k, ((k^2 - (k-1)*(d+1) : ℕ) : ℤ)

/-- This version permits equality of the masses, used at lengths 3, 5, 7 and 9.
The strict inequality comes from the center entry of a sign vector. -/
theorem of_certificate {k z : ℕ} (hk : 1 ≤ k) (hz : k^2 = 2*z+1)
    (u w : ℤ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (D : ℕ → ℤ) (hD : ∀ i ≤ 2*z, D (flip z i) = D i)
    (mass : u * totalSteps k + w ≤ ∑ i ∈ range (k^2), D i)
    (certificate : Certified z (weighted k u w D)) : ForcesTwo (k^2) k := by
  obtain ⟨s,t,U,V,hp,hm⟩ := certificate
  intro f hf
  have hc : coords f z ≠ 0 := by
    have H := hf (z+1) (by omega) (by omega)
    intro e
    unfold coords at e
    rw [e] at H
    exact (by decide : (0:ℤ)^2 ≠ 1) H
  have pos := strict_of_blocks (weighted_flip hz hk u w D hD) hp hm (coords f) hc
  rw [← hz, eval_weighted k hk u w D f hf] at pos
  by_contra hb
  have avoid (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (he : a+(k-1)*d ≤ k^2) :
      ap k f a d ^ 2 ≤ 1 := by
    have h : |ap k f a d| < 2 := lt_of_not_ge (fun h => hb ⟨a,d,ha,hd,he,h⟩)
    exact Period.ap_sq_le_one (by omega)
  have bound (d : ℕ) (_ : d ∈ range k) :
      (∑ a ∈ range (k^2-(k-1)*(d+1)), ap k f (a+1) (d+1) ^ 2) ≤
        ((k^2 - (k-1)*(d+1) : ℕ) : ℤ) := by
    have ht : (∑ a ∈ range (k^2-(k-1)*(d+1)), ap k f (a+1) (d+1) ^ 2) ≤
        ∑ _ ∈ range (k^2-(k-1)*(d+1)), (1:ℤ) := by
      apply sum_le_sum
      intro a ha
      rw [mem_range] at ha
      exact avoid _ _ (by omega) (by omega) (by omega)
    simpa using ht
  have main := mul_le_mul_of_nonneg_left (sum_le_sum bound) hu
  have last := mul_le_mul_of_nonneg_left
    (avoid 1 (k+1) (by decide) (by omega) (by have := last_start hk; omega)) hw
  unfold totalSteps at mass
  linarith only [pos,main,last,mass]

end Erdos176.Goss.Pivots
#print axioms Erdos176.Goss.Pivots.of_certificate
