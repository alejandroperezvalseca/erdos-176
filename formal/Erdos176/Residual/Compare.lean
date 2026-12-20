import Erdos176.Residual.Strip

/-! Integer parameters for three projections. -/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def ramp (L i : ℕ) : ℤ := (L-i : ℕ)
lemma ramp_nonneg (L i : ℕ) : 0 ≤ ramp L i := Nat.cast_nonneg _

variable {K : ℕ} {r a b c d A : ℤ}

lemma by_strip (safe : Safe (k^2) k f) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (ha : ∑ i ∈ range L, ramp L i = A) (ha' : 0 ≤ A) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (ha0 : 2*r ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : ∀ j ∈ range M, 0 ≤ fee K (ramp L) A j)
    (hv : ∀ j ∈ range M, 0 ≤ factor K r a b c j)
    (hs : ∀ j, 4*(2*j+2) ≤ k+1 → lower k r a b c j ≤ d*variance k j f)
    (h : 512*d*K^3*cap K L (ramp L) A <
      A*(∑ j ∈ range M, fee K (ramp L) A j*lower K r a b c j)) : False := by
  refine exclude safe hK hk hM hL (ramp_nonneg L) ha ha' hd _ hf ?_ h
  intro j hj
  have hh := lower_mono hk (by omega : 4*(2*j+2) ≤ K+1) hr ha0 hb hc
    (hv j (mem_range.mpr hj))
  linarith only [hh,mul_le_mul_of_nonneg_left (hs j (by omega))
    (show 0 ≤ (K:ℤ)^3 by positivity)]

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

lemma even_half (safe : Safe (k^2) k f) (hk : 488 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  exact by_strip (L:=10) (M:=25) (A:=55) (d:=8) (r:=1) (a:=98) (b:=16) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => even_strip safe (by omega) hp hh hj) (by decide)

lemma light_case (safe : Safe (k^2) k f) (hk : 549 ≤ k) (hp : k+1=2*h)
    (hh : Interior.low k h f) : False := by
  exact by_strip (L:=11) (M:=25) (A:=66) (d:=9) (r:=1) (a:=108) (b:=18) (c:=9)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => low_strip safe (by omega) hp hh hj) (by decide)

lemma heavy_case (safe : Safe (k^2) k f) (hk : 552 ≤ k) (hp : k+1=2*h)
    (hh : Interior.high k h f) : False := by
  exact by_strip (L:=12) (M:=17) (A:=78) (d:=20) (r:=3) (a:=320) (b:=80) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => high_strip safe (by omega) hp hh hj) (by decide)

end Erdos176.Residual

#print axioms Erdos176.Residual.even_half
#print axioms Erdos176.Residual.light_case
#print axioms Erdos176.Residual.heavy_case
