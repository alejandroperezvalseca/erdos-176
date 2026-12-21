import Erdos176.Trim.Cost

/-! Scale a different lower bound on each strip at the same threshold. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

open Residual
variable {L M : ℕ}

variable {K : ℕ} {r b c d A : ℤ} {a : ℕ → ℤ}

lemma by_strip (safe : Safe (k^2) k f) (hK : 70 ≤ K) (hk : K ≤ k)
    (hM : 288*M+560 ≤ 31*K) (hL : 2*L ≤ K+1)
    (ha : ∑ i ∈ range L, ramp L i = A) (ha' : 0 ≤ A) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (ha0 : ∀ j, 2*r ≤ a j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : ∀ j ∈ range M, 0 ≤ Residual.fee K (ramp L) A j)
    (hv : ∀ j ∈ range M, 0 ≤ factor K r (a j) b c j)
    (hs : ∀ j, 4*(2*j+2) ≤ k+1 → lower k r (a j) b c j ≤ d*variance k j f)
    (h : 512*d*K^3*Residual.cap K L (ramp L) A <
      A*(∑ j ∈ range M, Residual.fee K (ramp L) A j*lower K r (a j) b c j)) : False := by
  refine exclude safe hK hk hM hL (ramp_nonneg L) ha ha' hd _ hf ?_ h
  intro j hj
  have hh := lower_mono hk (by omega : 4*(2*j+2) ≤ K+1) hr (ha0 j) hb hc
    (hv j (mem_range.mpr hj))
  linarith only [hh,mul_le_mul_of_nonneg_left (hs j (by omega))
    (show 0 ≤ (K:ℤ)^3 by positivity)]

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

lemma even_half (safe : Safe (k^2) k f) (hk : 435 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  exact by_strip (L:=10) (M:=25) (A:=55) (d:=8) (r:=1) (a:=fun j => 42+16*((2-j:ℕ):ℤ)) (b:=16) (c:=0)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro j;dsimp only;omega) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => even_rows safe (by omega) hp hh hj) (by decide)

lemma light_case (safe : Safe (k^2) k f) (hk : 487 ≤ k) (hp : k+1=2*h)
    (hh : Interior.low k h f) : False := by
  exact by_strip (L:=10) (M:=25) (A:=55) (d:=9) (r:=1) (a:=fun j => 45+18*((2-j:ℕ):ℤ)) (b:=18) (c:=9)
    safe (by decide) hk (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by intro j;dsimp only;omega) (by decide) (by decide) (by decide) (by decide)
    (fun _ hj => light_rows safe (by omega) hp hh hj) (by decide)

end Erdos176.Trim

#print axioms Erdos176.Trim.even_half
#print axioms Erdos176.Trim.light_case
