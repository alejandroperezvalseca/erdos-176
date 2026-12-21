import Erdos176.Mirror.Weight

/-! Count only extra steps which still hit the opposite strip. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror

def validExtra (k i j : ℕ) (y : ℤ) :=
  (extras k i y).filter (fun d => core k j (y+gap k j i*d))

lemma count_extra (hi : i≤j) (hj : 4*(j+1) ≤ k+1) (y : ℤ) :
    (validExtra k i j y).card ≤ i := by
  apply span_bound
  intro a ha b hb
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  obtain ⟨hb',hb''⟩ := mem_filter.mp hb
  obtain ⟨ha',hu⟩ := mem_sdiff.mp ha'
  obtain ⟨hb',hv⟩ := mem_sdiff.mp hb'
  obtain ⟨ha',ha0⟩ := mem_filter.mp ha'
  obtain ⟨hb',hb0⟩ := mem_filter.mp hb'
  have hk : 1 ≤ k := by omega
  rw [mem_steps hk,inside] at hu hv
  by_contra! h
  have hc := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℤ) k)
  have he := mul_le_mul_of_nonneg_left (mem_Ioo.mp ha').1.le (Nat.cast_nonneg (α:=ℤ) i)
  have hf := mul_le_mul_of_nonneg_left (mem_Ioo.mp hb').2.le (Nat.cast_nonneg (α:=ℤ) i)
  have h1 : y+k*a < (k:ℤ)^2 := by linarith only [hc,hf,hb0.2]
  have h2 : (0:ℤ) ≤ y+k*b := by linarith only [hc,he,ha0.1]
  have ha1 : y+k*a < 0 := by omega
  have hb1 : (k:ℤ)^2 ≤ y+k*b := by omega
  have ht : (k:ℤ) < b-a := by
    by_contra! h0
    linarith only [ha1,hb1,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℤ) k)]
  have hw := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ gap k j i by unfold Mirror.gap;omega)
  have h3 := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ j by omega)
    (Nat.cast_nonneg (α:=ℤ) k)
  unfold core Mirror.gap at ha'' hb''
  unfold Mirror.gap at hw
  linarith only [ha''.1,hb''.2,hw,h3,Nat.cast_nonneg (α:=ℤ) j]

end Erdos176.Restore
