import Erdos176.Residual.Compare
import Erdos176.Odd.Bundle

/-! The same residual projection with a variance estimate from interlacing. -/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {K r : ℕ} {A : ℤ}

lemma strip_price_ge (hk : K ≤ k) (hj : 2*j<K) (r : ℕ) :
    (k:ℤ)^2*Odd.stripPrice K r j ≤ (K:ℤ)^2*Odd.stripPrice k r j := by
  have he : (k:ℤ)*(K-1-2*j:ℤ) ≤ K*(k-1-2*j:ℤ) := by
    linarith only [mul_nonneg (show (0:ℤ) ≤ k-K by omega)
      (show 0 ≤ 1+2*(j:ℤ) by positivity)]
  have hs := mul_self_le_mul_self
    (mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) (show (0:ℤ) ≤ K-1-2*j by omega)) he
  have ht : (K:ℤ)^2 ≤ (k:ℤ)^2 := by gcongr
  unfold Odd.stripPrice
  linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg (2*(r:ℤ)*(j+1:ℤ)))]

lemma divisor_lower (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hk : K ≤ k) (hk' : 2 ≤ k) (hj : 2*j<K)
    (hp : 0 ≤ Odd.stripPrice K r j) :
    (k:ℤ)^3*(K*Odd.stripPrice K r j) ≤ r*(K:ℤ)^3*variance k j f := by
  have hu := Odd.strip_odd safe hr ho hd hk' (show 2*j<k by omega)
  have he := strip_price_ge hk hj r
  have hh : 0 ≤ Odd.stripPrice k r j := by
    have hK : 0 < K := by omega
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (sq_nonneg _) hp).trans he) (by positivity)
  have hs : (k:ℤ)*Odd.stripPrice k r j ≤ r*variance k j f := by linarith only [hu,hh]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℤ)*K by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (K:ℤ)^3 by positivity)]

lemma by_divisor (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (ha : ∑ i ∈ range L, ramp L i = A) (ha' : 0 ≤ A)
    (hf : ∀ j ∈ range M, 0 ≤ fee K (ramp L) A j)
    (hv : ∀ j ∈ range M, 0 ≤ Odd.stripPrice K r j)
    (h : 512*(r:ℤ)*K^3*cap K L (ramp L) A <
      A*(∑ j ∈ range M, fee K (ramp L) A j*(K*Odd.stripPrice K r j))) : False := by
  refine exclude safe hK hk hM hL (ramp_nonneg L) ha ha' (Nat.cast_nonneg r)
    (fun j => (K:ℤ)*Odd.stripPrice K r j) hf ?_ h
  intro j hj
  exact divisor_lower safe hr ho hd hk (by omega) (by omega) (hv j (mem_range.mpr hj))

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

lemma divisor3 (safe : Safe (k^2) k f) (hk : 182 ≤ k) (hd : 3 ∣ k+1) : False := by
  exact by_divisor (L:=6) (M:=12) (A:=21) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor5 (safe : Safe (k^2) k f) (hk : 248 ≤ k) (hd : 5 ∣ k+1) : False := by
  exact by_divisor (L:=7) (M:=16) (A:=28) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor7 (safe : Safe (k^2) k f) (hk : 320 ≤ k) (hd : 7 ∣ k+1) : False := by
  exact by_divisor (L:=8) (M:=20) (A:=36) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma divisor11 (safe : Safe (k^2) k f) (hk : 490 ≤ k) (hd : 11 ∣ k+1) : False := by
  exact by_divisor (L:=10) (M:=20) (A:=55) safe (by decide) (by decide) hd (by decide)
    hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos176.Residual

#print axioms Erdos176.Residual.divisor3
#print axioms Erdos176.Residual.divisor5
#print axioms Erdos176.Residual.divisor7
#print axioms Erdos176.Residual.divisor11
