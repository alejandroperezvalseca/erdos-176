import Erdos176.Odd.Rates
import Erdos176.Odd.Bundle

/-! Monotone comparisons reduce a whole progression of lengths to integer arithmetic at one threshold. -/
namespace Erdos176.Odd
open Finset Stability Center
open Four (Safe)
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {K a r L t j : ℕ}

def share (K a j : ℕ) : ℤ := a*rate K j-160*K

lemma coeff_ge (hk : K ≤ k) (hK : 150 ≤ K) (a j : ℕ) :
    (k:ℤ)^2*share K a j ≤ K*coeff k a j := by
  have hc : (k:ℤ)≥K := by omega
  have hx : (k:ℤ)*rate K j ≤ K*rate k j := by
    unfold rate
    linarith only [hc,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) j)]
  have he := mul_le_mul_of_nonneg_left hx (show 0≤(k:ℤ)*a by positivity)
  have hy : ((k:ℤ)-1)^2 ≤ (k:ℤ)^2 := by linarith
  unfold share coeff
  linarith only [he,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℤ) K)]

lemma price_ge (hk : K ≤ k) (hj : 2*j<K) (r : ℕ) :
    (k:ℤ)^2*stripPrice K r j ≤ (K:ℤ)^2*stripPrice k r j := by
  have hc : (k:ℤ)≥K := by omega
  have hh : (k:ℤ)*(K-1-2*j:ℤ) ≤ K*(k-1-2*j:ℤ) := by
    linarith only [hc,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) j)]
  have hp := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (show (0:ℤ)≤K-1-2*j by omega)) hh 2
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    (sq_nonneg (2*(r:ℤ)*(j+1:ℤ)))
  unfold stripPrice
  linarith only [hp,he]

lemma one_term (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hk : K ≤ k) (hK : 150 ≤ K)
    (hj : 2*j<K) (hc : 0 ≤ share K a j) :
    (k:ℤ)^5*(share K a j*stripPrice K r j) ≤
      r*(K:ℤ)^3*(coeff k a j*variance k j f) := by
  have hh := strip_odd safe hr ho hd (by omega) (by omega : 2*j<k)
  have he := price_ge hk hj r
  have hp : (k:ℤ)^3*stripPrice K r j ≤ r*(K:ℤ)^2*variance k j f := by
    by_cases hz : 0 ≤ stripPrice k r j
    · linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℤ) k),
        mul_le_mul_of_nonneg_left hh (sq_nonneg (K:ℤ)),
        mul_nonneg (sq_nonneg (K:ℤ)) hz]
    have hn : (k:ℤ)^2*stripPrice K r j ≤ 0 :=
      he.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hz))
    have hu := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) k) hn
    linarith only [hu,mul_nonneg (show 0≤r*(K:ℤ)^2 by positivity) (var_pos safe.sign k j)]
  have hx := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg (k:ℤ)) hc)
  have hy := mul_le_mul_of_nonneg_left (coeff_ge hk hK a j)
    (mul_nonneg (show 0≤r*(K:ℤ)^2 by positivity) (var_pos safe.sign k j))
  linarith only [hx,hy]

end Erdos176.Odd
