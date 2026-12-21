import Erdos176.Charges.Chain

/-! A progression of step D sees an odd cycle D times in a full period. -/
namespace Erdos176.Sectors
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {D a : ℕ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

lemma prediction (hw : binary w) (hp : r*D=k+1) (hr : r%2=1) (a : ℕ) :
    (D:ℤ) ≤ |ap (k+1) (fun x => w x) a D| := by
  let g (x : ℕ) := w x
  have hh (i : ℕ) : ap r g (a+i*r*D) D=ap r g a D := by
    refine sum_congr rfl fun t _ => ?_
    have hx : ((a+i*r*D+t*D:ℕ):ZMod (k+1))=((a+t*D:ℕ):ZMod (k+1)) := by
      rw [mul_assoc i,hp,Nat.cast_add,Nat.cast_add,Nat.cast_mul i,
        ZMod.natCast_self,mul_zero,add_zero,Nat.cast_add]
    exact congrArg w hx
  have he : ap (k+1) g a D=(D:ℤ)*ap r g a D := by
    conv => lhs; arg 1; rw [← hp,mul_comm]
    rw [Stability.decompose]
    simp only [hh,sum_const,card_range,nsmul_eq_mul]
  have ho := Period.sum_parity (show Period.Signs g from fun _ => hw _) r a D
  have hu : 1 ≤ |ap r g a D| := by rw [le_abs];omega
  change _ ≤ |ap (k+1) g a D|
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg D)

lemma block (safe : Safe (k^2) k f) (hw : binary w) (hp : r*D=k+1) (hr : r%2=1)
    (hd : 0 < D) (ha : j*(k+1) ≤ a) (hb : a+k*D < (k-1-j)*(k+1)) :
    (D:ℤ)-2 ≤ 2*ap (k+1) (discrepancy w (mask k j w f)) a D := by
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k-1-j=0 by omega,zero_mul] at hb
    omega
  have hn := Nat.mul_le_mul_right (k+1) (show k-1-j ≤ k-1 by omega)
  have he := Stability.width_square hk
  have ht := Nat.mul_le_mul_right D (show k-1 ≤ k by omega)
  have hu : |ap (k+1) f a D| ≤ 2 := by
    have hh := abs_le.mp (safe.small a D hd (by omega))
    rw [ap_succ,abs_le]
    rcases safe.sign (a+k*D) with h|h <;> omega
  have hs : |ap (k+1) (fun x => w x) a D - ap (k+1) f a D| ≤
      2*ap (k+1) (discrepancy w (mask k j w f)) a D := by
    unfold ap
    rw [← sum_sub_distrib,mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    have hm := Nat.mul_le_mul_right D (show i ≤ k by have := mem_range.mp hi;omega)
    rw [discrepancy,mask,if_pos (by omega)]
    dsimp only
    rcases safe.sign (a+i*D) with h|h <;>
      rcases hw ((a+i*D:ℕ):ZMod (k+1)) with g|g <;> rw [h,g] <;> decide
  have hs' := abs_le.mp hs
  have hm := prediction hw hp hr a
  rw [le_abs] at hm
  rw [abs_le] at hu
  omega

end Erdos176.Sectors
