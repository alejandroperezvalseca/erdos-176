import Erdos176.Sectors.Progressions

/-! The odd columns split into D/2 disjoint progressions of step D. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

def oddErrors (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  if d.val%2=0 then (0:ℤ) else errors k h j f d

lemma reindex (F : ℕ → ℤ) (M D : ℕ) (he : D%2=0) :
    (∑ x ∈ range (M*D), if x%2=0 then 0 else F x) =
      ∑ b ∈ range (D/2), ap M F (b*2+1) D := by
  rw [Stability.blocks,sum_comm]
  let G (b : ℕ) := ∑ t ∈ range M, if (t*D+b)%2=0 then 0 else F (t*D+b)
  change (∑ b ∈ range D, G b) = _
  have hx : ∑ b ∈ range D, G b = ∑ b ∈ range (D/2), ∑ i ∈ range 2, G (b*2+i) := by
    simpa only [show D/2*2=D by omega] using Stability.blocks G (D/2) 2
  rw [hx]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_range_succ,sum_range_one,add_zero]
  have hz : G (b*2)=0 := by
    refine sum_eq_zero fun t _ => if_pos ?_
    simp only [Nat.add_mod,Nat.mul_mod,he,mul_zero,Nat.mod_self,Nat.zero_mod,add_zero]
  rw [hz,zero_add]
  refine sum_congr rfl fun t _ => ?_
  have hi : (t*D+(b*2+1))%2 ≠ 0 := by
    simp [Nat.add_mod,Nat.mul_mod,he]
  rw [if_neg hi,add_comm (t*D)]

lemma odd_floor (safe : Safe (k^2) k f) (hp : r*D=k+1) (hr : r%2=1)
    (he : D%2=0) (hL : 2*j+L*D ≤ k-1) (h : ℕ) :
    ((D/2:ℕ):ℤ)*((L:ℤ)*(D-2:ℤ)) ≤ 2*∑ d, oddErrors k h j f d := by
  let u := model k h f
  let F := discrepancy u (mask k j u f)
  have hc : (∑ d, oddErrors k h j f d) =
      ∑ x ∈ range ((k-1)*(k+1)), if x%2=0 then 0 else F x := by
    rw [← sum_range_cycle,Stability.blocks,sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have heq (t : ℕ) : (t*(k+1)+b)%2=b%2 := by
      have hh : (k+1)%2=0 := by rw [← hp,Nat.mul_mod,he,mul_zero,Nat.zero_mod]
      rw [Nat.add_mod,Nat.mul_mod,hh,mul_zero,Nat.zero_mod,zero_add,Nat.mod_mod]
    simp only [oddErrors,errors,Cycle.misses,val_cast _ (mem_range.mp hb),heq]
    by_cases hz : b%2=0
    · simp [hz]
    simp only [if_neg hz]
    rfl
  rw [hc,show (k-1)*(k+1)=(k-1)*r*D by rw [mul_assoc,hp],reindex _ _ _ he]
  have hb (b : ℕ) (hm : b ∈ range (D/2)) :
      (L:ℤ)*(D-2:ℤ) ≤ 2*ap ((k-1)*r) F (b*2+1) D :=
    residue safe (model_binary k h f) hp hr (by have := mem_range.mp hm;omega) hL
  simpa only [sum_const,card_range,nsmul_eq_mul,← mul_sum] using sum_le_sum hb

#print axioms odd_floor

end Erdos176.Sectors
