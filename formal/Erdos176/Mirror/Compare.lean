import Erdos176.Mirror.Scale
import Erdos176.Residual.Divisor
import Erdos176.Trim.Heavy

/-! A ramp at each end and another ramp on the centered tests. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j L M K : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000
open Residual
variable {A : ℤ} {a : ℕ → ℤ} {c b d r : ℤ} {t : ℕ}

def repeats (i : ℕ) := if i=0 then 0 else i+1
def probes (M t i : ℕ) : ℤ := t*ramp M i

lemma probes_nonneg (M t i : ℕ) : 0 ≤ probes M t i :=
  mul_nonneg (Nat.cast_nonneg _) (ramp_nonneg _ _)

def unitCost (K L M t : ℕ) (A : ℤ) (j : ℕ) :=
  charge K M (ramp L) (probes M t) repeats A (100*M) j

def valid (K M : ℕ) := ∀ i ∈ range M, i ≤ repeats i ∧ K^2 ≤ (K-i)*(K+repeats i)
instance (K M : ℕ) : Decidable (valid K M) := by
  unfold valid
  infer_instance

lemma by_strip (safe : Safe (k^2) k f) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (ha : ∑ i ∈ range L, ramp L i = A) (ha' : 0 ≤ A) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (ha0 : ∀ j, 2*r ≤ a j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : valid K M) (hf : ∀ j ∈ range M, 0 ≤ unitCost K L M t A j)
    (hv : ∀ j ∈ range M, 0 ≤ factor K r (a j) b c j)
    (hs : ∀ j, 4*(2*j+2) ≤ k+1 → lower k r (a j) b c j ≤ d*variance k j f)
    (h : 16*(100*M:ℤ)^2*d*K^3*Residual.cap K L (ramp L) A <
      A*(∑ j ∈ range M, unitCost K L M t A j*lower K r (a j) b c j)) : False := by
  refine Mirror.exclude safe hK hk hM hL (ramp_nonneg L) ha ha' hd
    (probes_nonneg M t) (show (0:ℤ) ≤ 100*M by positivity) he _ hf ?_ h
  intro j hj
  have hh := lower_mono hk (by omega : 4*(2*j+2) ≤ K+1) hr (ha0 j) hb hc
    (hv j (mem_range.mpr hj))
  linarith only [hh,mul_le_mul_of_nonneg_left (hs j (by omega))
    (show 0 ≤ (K:ℤ)^3 by positivity)]

lemma by_divisor {o : ℕ} (safe : Safe (k^2) k f) (hr : 2 ≤ o) (ho : o%2=1)
    (hd : o ∣ k+1) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (ha : ∑ i ∈ range L, ramp L i = A) (ha' : 0 ≤ A)
    (he : valid K M) (hf : ∀ j ∈ range M, 0 ≤ unitCost K L M t A j)
    (hv : ∀ j ∈ range M, 0 ≤ Odd.stripPrice K o j)
    (h : 16*(100*M:ℤ)^2*(o:ℤ)*K^3*cap K L (ramp L) A <
      A*(∑ j ∈ range M, unitCost K L M t A j*(K*Odd.stripPrice K o j))) : False := by
  refine Mirror.exclude safe hK hk hM hL (ramp_nonneg L) ha ha' (Nat.cast_nonneg o)
    (probes_nonneg M t) (show (0:ℤ) ≤ 100*M by positivity) he
    (fun j => (K:ℤ)*Odd.stripPrice K o j) hf ?_ h
  intro j hj
  exact divisor_lower safe hr ho hd hk (by omega) (by omega) (hv j (mem_range.mpr hj))

end Erdos176.Mirror
