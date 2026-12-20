import Erdos176.Residual.Projection

/-!
A single integer comparison controls all lengths beyond a fixed K.
We scale the price by k, the variance by k cubed and the upper cost by k.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {K : ℕ} {u : ℕ → ℤ} {A d : ℤ}

def slack (k : ℕ) : ℤ := (5*(k:ℤ))/16-8

def fee (K : ℕ) (u : ℕ → ℤ) (A : ℤ) (j : ℕ) :=
  (174*(K:ℤ)-16*(54+168*j))*A-384*K*u j

def cap (K L : ℕ) (u : ℕ → ℤ) (A : ℤ) :=
  (K:ℤ)*mass L u+4*overlap L u+16*A*delay L u

lemma valid_slack (hk : 70 ≤ k) :
    22*(k:ℤ)*(8+slack k)+(8+slack k)^2+128 ≤ 7*(k:ℤ)^2 := by
  have ha : 0 ≤ (8+slack k) := by unfold slack;omega
  have hb : 16*(8+slack k) ≤ 5*k := by unfold slack;omega
  have hc : (70:ℤ)^2 ≤ (k:ℤ)^2 := by gcongr;omega
  linarith only [hc,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℤ) k),
    mul_self_le_mul_self (by positivity) hb]

lemma price_ge (hk : K ≤ k) (hu : 0 ≤ u j) (ha : 0 ≤ A) :
    (k:ℤ)*fee K u A j ≤ 16*K*price k u A (slack k) j := by
  have hz : 5*(k:ℤ)-144 ≤ 16*slack k := by unfold slack;omega
  have hm : (K:ℤ) ≤ k := by omega
  unfold fee price
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ (K:ℤ)*A by positivity),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (864+2688*(j:ℤ))*A by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℤ) K) hu]

lemma cost_le (hk : K ≤ k) (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ A) :
    (K:ℤ)*expense k L u A ≤ k*cap K L u A := by
  have hp : 0 ≤ mass L u := sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : 0 ≤ delay L u := sum_nonneg (fun i _ =>
    mul_nonneg (hu i) (Nat.cast_nonneg _))
  have hr : 0 ≤ overlap L u := sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hu i) (hu j)) (Nat.cast_nonneg _)))
  unfold expense cap
  linarith only [mul_le_mul_of_nonneg_right (show (K:ℤ) ≤ k by omega)
    (show 0 ≤ 4*overlap L u+16*A*delay L u by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℤ) K) hp]

theorem exclude (safe : Safe (k^2) k f) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i = A)
    (ha' : 0 ≤ A) (hd : 0 ≤ d)
    (v : ℕ → ℤ) (hf : ∀ j ∈ range M, 0 ≤ fee K u A j)
    (hv : ∀ j<M, (k:ℤ)^3*v j ≤ d*K^3*variance k j f)
    (h : 512*d*K^3*cap K L u A < A*(∑ j ∈ range M, fee K u A j*v j)) : False := by
  have hp := project safe (by omega) (by omega : 2*M ≤ k+1)
    (by omega : 2*L ≤ k+1) hu ha ha' (valid_slack (by omega)) (by unfold slack;omega)
  have hh (j : ℕ) (hj : j ∈ range M) :
      (k:ℤ)^4*(fee K u A j*v j) ≤
        16*d*K^4*(price k u A (slack k) j*variance k j f) := by
    have h1 := mul_le_mul_of_nonneg_left (hv j (mem_range.mp hj))
      (mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) (hf j hj))
    have h2 := mul_le_mul_of_nonneg_right (price_ge hk (hu j) ha')
      (show 0 ≤ d*K^3*variance k j f from
        mul_nonneg (by positivity) (var_pos safe.sign _ _))
    linarith only [h1,h2]
  have hs := sum_le_sum hh
  rw [← mul_sum,← mul_sum] at hs
  have hl := mul_le_mul_of_nonneg_left hs ha'
  have hu' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 16*d*K^4 by positivity)
  have hc := mul_le_mul_of_nonneg_left (cost_le (L:=L) hk hu ha')
    (show 0 ≤ 512*d*K^3*k^3 by positivity)
  have hk' : 0 < k := by omega
  have ht := mul_lt_mul_of_pos_left h (show 0 < (k:ℤ)^4 by positivity)
  linarith only [ht,hl,hu',hc]

end Erdos176.Residual
