import Erdos176.Residual.Scale
import Erdos176.Interior.Tilted
import Erdos176.Interior.Volume

/-!
Preserve the product in each of the three interior variance estimates.
Both factors admit monotone lower bounds after division by the appropriate
power of k.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Grid Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {K : ℕ} {r a b c d : ℤ}

def factor (k : ℕ) (r a b c : ℤ) (j : ℕ) :=
  r*((k:ℤ)+1)^2-(a+b*j)*(k+1)-c

def lower (k : ℕ) (r a b c : ℤ) (j : ℕ) :=
  ((k:ℤ)-4*j-3)*factor k r a b c j

lemma lower_mono (hk : K ≤ k) (hj : 4*(2*j+2) ≤ K+1)
    (hr : 0 ≤ r) (ha : 2*r ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : 0 ≤ factor K r a b c j) :
    (k:ℤ)^3*lower K r a b c j ≤ (K:ℤ)^3*lower k r a b c j := by
  have ht : 0 ≤ (k:ℤ)-K := by omega
  have hh : 0 ≤ (4*(j:ℤ)+3)*((k:ℤ)-K) := by positivity
  have he : (k:ℤ)*((K:ℤ)-4*j-3) ≤ (K:ℤ)*((k:ℤ)-4*j-3) := by linarith only [hh]
  have h1 : 0 ≤ a+b*j-2*r := by linarith only [ha,mul_nonneg hb (Nat.cast_nonneg (α:=ℤ) j)]
  have h2 : 0 ≤ a+b*j-r+c := by linarith only [hr,h1,hc]
  have hf : (k:ℤ)^2*factor K r a b c j ≤ (K:ℤ)^2*factor k r a b c j := by
    have hu : 0 ≤ ((k:ℤ)-K)*(K*k*(a+b*j-2*r)+((k:ℤ)+K)*(a+b*j-r+c)) := by positivity
    unfold factor;linarith only [hu]
  unfold lower
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (k:ℤ)^2*factor K r a b c j by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (K:ℤ)*((k:ℤ)-4*j-3) from mul_nonneg
      (Nat.cast_nonneg _) (by omega))]

lemma even_strip (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    lower k 1 98 16 0 j ≤ 8*variance k j f := by
  have hw := model_binary k h f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hv := Cap.even_volume hp hw (model_anti hp f) hg hh
  have he := Cap.full_lower safe (by omega)
  have hu := Interior.from_volume safe hk hp hj (r:=4) (by decide) (by linarith only [hv,he])
  unfold lower factor
  linarith only [hu]

lemma low_strip (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (h1 : Interior.low k h f) (hj : 4*(2*j+2) ≤ k+1) :
    lower k 1 108 18 9 j ≤ 9*variance k j f := by
  have hx := Interior.total safe hk hp (show j+3 ≤ k by omega)
  have he := Interior.group_price safe (by omega) hp hj
  have hm : 0 ≤ (k:ℤ)-4*j-3 := by omega
  unfold Interior.low at h1
  have hu := mul_le_mul_of_nonneg_left h1 hm
  have hv := mul_le_mul_of_nonneg_left hx hm
  unfold lower factor
  linarith only [hu,hv,he]

lemma high_strip (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (h2 : Interior.high k h f) (hj : 4*(2*j+2) ≤ k+1) :
    lower k 3 320 80 0 j ≤ 20*variance k j f := by
  have hs := sum_le_sum (s:=range (k+1))
    (fun _ hb => Interior.strip_distance safe hk hp hj (mem_range.mp hb))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← distance_split] at hs
  push_cast at hs
  unfold Interior.high at h2
  have hu := mul_le_mul_of_nonneg_left h2 (show (0:ℤ) ≤ k-4*j-3 by omega)
  unfold lower factor variance
  linarith only [hs,hu]

end Erdos176.Residual
