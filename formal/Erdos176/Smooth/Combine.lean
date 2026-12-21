import Erdos176.Smooth.Blend
import Erdos176.Residual.Norm

/-! Sum the bounds for pairs of translates with nonnegative weights. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def plane (k L : ℕ) (u : ℕ → ℤ) (F : ℕ → Circle k → Circle k → ℤ) (b d : Circle k) :=
  ∑ i ∈ range L, u i * F i b d

lemma superpose (k L : ℕ) (u : ℕ → ℤ) (F : ℕ → Circle k → Circle k → ℤ) :
    bil (plane k L u F) (plane k L u F) =
      ∑ i ∈ range L, ∑ j ∈ range L, (u i*u j) * bil (F i) (F j) := by
  let T (b d : Circle k) (i j : ℕ) := (u i*F i b d)*(u j*F j b d)
  have he (d : Circle k) :
      (∑ b : Circle k, plane k L u F b d*plane k L u F b d) =
      ∑ i ∈ range L, ∑ j ∈ range L, ∑ b : Circle k, T b d i j := by
    simp only [plane,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold bil
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [mul_sum]
  exact sum_congr rfl (fun d _ => sum_congr rfl (fun b _ => by unfold T;ring))

variable {u : ℕ → ℤ} {D A : ℤ}

lemma combine (hu : ∀ i, 0 ≤ u i) (F : ℕ → Circle k → Circle k → ℤ)
    (hh : ∀ i<L, ∀ j<L, bil (F i) (F j) ≤ 2*tick k f i j+D) :
    bil (plane k L u F) (plane k L u F) ≤
      2*((k:ℤ)+1)*energy k f * Residual.mass L u + D*(∑ i ∈ range L, u i)^2 := by
  have h (i : ℕ) (hi : i ∈ range L) (j : ℕ) (hj : j ∈ range L) :
      u i*u j*bil (F i) (F j) ≤
      2*((k:ℤ)+1)*energy k f * (if i=j then (u i)^2 else 0)+D*(u i*u j) := by
    have hc := mul_le_mul_of_nonneg_left (hh i (mem_range.mp hi) j (mem_range.mp hj))
      (mul_nonneg (hu i) (hu j))
    unfold tick at hc
    split_ifs at * with he
    · subst j;linarith only [hc]
    · linarith only [hc]
  have hs := sum_le_sum (s:=range L) (fun i hi => sum_le_sum (h i hi))
  have hd (i : ℕ) (hi : i ∈ range L) :
      (∑ j ∈ range L, if i=j then (u i)^2 else 0) = (u i)^2 := by simp [hi]
  rw [superpose]
  simp only [← mul_sum,sum_add_distrib] at hs
  rw [sum_congr rfl hd,← sum_mul] at hs
  simpa only [sq,Residual.mass] using hs

theorem kernel_estimate (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L ≤ k)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) :
    bil (kernel L u (V k f)) (kernel L u (V k f)) ≤
      2*((k:ℤ)+1)*energy k f * Residual.mass L u + 16*((k:ℤ)+1)^2*A^2 := by
  rw [← ha]
  exact combine hu (slots (V k f)) (fun _ hi _ hj => slots_bil safe hk hl hi hj)

theorem flux_estimate (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hl : 2*L ≤ k)
    (hu : ∀ i, 0 ≤ u i) :
    bil (flux L u (V k f)) (flux L u (V k f)) ≤
      2*((k:ℤ)+1)*energy k f * Residual.mass L (tail L u)
      + 8*((k:ℤ)+1)^2*(∑ i ∈ range L, tail L u i)^2 :=
  combine (tail_nonneg L u hu) (delta (V k f)) (fun _ hi _ hj => delta_bil safe hk hl hi hj)

end Erdos176.Smooth
