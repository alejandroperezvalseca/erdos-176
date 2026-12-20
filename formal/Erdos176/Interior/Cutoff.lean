import Erdos176.Interior.Compare
import Erdos176.Interior.Distance

/-!
Numerical consequences of the three strip bounds. All finite sums here
are reduced by the Lean kernel.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

lemma even_half (safe : Safe (k^2) k f) (hk : 894 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) : False := by
  have ht : 894 ≤ (k:ℤ) := by omega
  have hsq := sq_nonneg ((k:ℤ)-894)
  refine impossible (r:=1) (a:=99) (b:=20) (d:=8) (z:=272) (M:=40) (L:=13)
    safe (by omega) (by omega) (by decide) (by omega) (by decide) ?_ (by omega) (by omega) ?_ ?_
  · linarith only [ht,hsq]
  · intro j hj
    rw [one_mul]
    exact strip_even safe (by omega) hp hh (by omega)
  · have hs : (∑ j ∈ range 40, (j:ℤ)) = 780 := by decide
    have hu : (∑ j ∈ range 40, (j:ℤ)^2) = 20540 := by decide
    rw [polynomial,hs,hu]
    push_cast
    linarith only [ht,hsq]

lemma first_case (safe : Safe (k^2) k f) (hk : 1389 ≤ k) (hp : k+1=2*h)
    (hh : first k h f) : False := by
  have ht : 1389 ≤ (k:ℤ) := by omega
  have hsq := sq_nonneg ((k:ℤ)-1389)
  refine impossible (r:=1) (a:=147) (b:=28) (d:=12) (z:=427) (M:=45) (L:=16)
    safe (by omega) (by omega) (by decide) (by omega) (by decide) ?_ (by omega) (by omega) ?_ ?_
  · linarith only [ht,hsq]
  · intro j hj
    rw [one_mul]
    exact strip_first safe (by omega) hp hh (by omega)
  · have hs : (∑ j ∈ range 45, (j:ℤ)) = 990 := by decide
    have hu : (∑ j ∈ range 45, (j:ℤ)^2) = 29370 := by decide
    rw [polynomial,hs,hu]
    push_cast
    linarith only [ht,hsq]

lemma second_case (safe : Safe (k^2) k f) (hk : 1208 ≤ k) (hp : k+1=2*h)
    (hh : second k h f) : False := by
  have ht : 1208 ≤ (k:ℤ) := by omega
  have hsq := sq_nonneg ((k:ℤ)-1208)
  refine impossible (r:=1) (a:=128) (b:=36) (d:=8) (z:=370) (M:=31) (L:=15)
    safe (by omega) (by omega) (by decide) (by omega) (by decide) ?_ (by omega) (by omega) ?_ ?_
  · linarith only [ht,hsq]
  · intro j hj
    rw [one_mul]
    exact strip_second safe (by omega) hp hh (by omega)
  · have hs : (∑ j ∈ range 31, (j:ℤ)) = 465 := by decide
    have hu : (∑ j ∈ range 31, (j:ℤ)^2) = 9455 := by decide
    rw [polynomial,hs,hu]
    push_cast
    linarith only [ht,hsq]

theorem three (safe : Safe (k^2) k f) (hk : 894 ≤ k) (hm : k%4=3) : False :=
  even_half (h:=(k+1)/2) safe hk (by omega) (by omega)

theorem one (safe : Safe (k^2) k f) (hk : 1389 ≤ k) (hm : k%4=1) : False := by
  have hp : k+1=2*((k+1)/2) := by omega
  by_cases hd : 3 ∣ k+1
  · exact divisor_impossible safe (by omega) (by omega) 3 (by decide) (by decide) hd (by omega)
  rcases alternative safe (by omega) hp (by omega)
    (Nat.prime_three.coprime_iff_not_dvd.mpr hd) with h1|h2
  · exact first_case safe hk hp h1
  · exact second_case safe (by omega) hp h2

end Erdos176.Interior
#print axioms Erdos176.Interior.three
#print axioms Erdos176.Interior.one
