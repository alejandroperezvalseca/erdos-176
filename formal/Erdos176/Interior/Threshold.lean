import Erdos176.Interior.Cutoff
import Erdos176.Interior.Tilted
import Erdos176.Odd.Special

/-! Two polynomial comparisons and the last residue class below 1011. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

lemma light_case (safe : Safe (k^2) k f) (hk : 1011 ≤ k) (hp : k+1=2*h)
    (hh : low k h f) : False := by
  have ht : 1011 ≤ (k:ℤ) := by omega
  have hsq := sq_nonneg ((k:ℤ)-1011)
  refine impossible (r:=1) (a:=109) (b:=22) (d:=9) (z:=309) (M:=42) (L:=14)
    safe (by omega) (by omega) (by decide) (by omega) (by decide) ?_ (by omega) (by omega) ?_ ?_
  · linarith only [ht,hsq]
  · intro j hj
    rw [one_mul]
    exact strip_low safe (by omega) hp hh (by omega)
  · have hs : (∑ j ∈ range 42, (j:ℤ)) = 861 := by decide
    have hu : (∑ j ∈ range 42, (j:ℤ)^2) = 23821 := by decide
    rw [polynomial,hs,hu]
    push_cast
    linarith only [ht,hsq]

lemma heavy_case (safe : Safe (k^2) k f) (hk : 980 ≤ k) (hp : k+1=2*h)
    (hh : high k h f) : False := by
  have ht : 980 ≤ (k:ℤ) := by omega
  have hsq := sq_nonneg ((k:ℤ)-980)
  refine impossible (r:=3) (a:=323) (b:=92) (d:=20) (z:=299) (M:=29) (L:=14)
    safe (by omega) (by omega) (by decide) (by omega) (by decide) ?_ (by omega) (by omega) ?_ ?_
  · linarith only [ht,hsq]
  · intro j hj
    exact strip_high safe (by omega) hp hh (by omega)
  · have hs : (∑ j ∈ range 29, (j:ℤ)) = 406 := by decide
    have hu : (∑ j ∈ range 29, (j:ℤ)^2) = 7714 := by decide
    rw [polynomial,hs,hu]
    push_cast
    linarith only [ht,hsq]

theorem one_improved (safe : Safe (k^2) k f) (hk : 1006 ≤ k) (hm : k%4=1) : False := by
  by_cases hk' : 1011 ≤ k
  · have hp : k+1=2*((k+1)/2) := by omega
    by_cases hd : 3 ∣ k+1
    · exact divisor_impossible safe (by omega) (by omega) 3 (by decide) (by decide) hd (by omega)
    rcases tilted_cases safe (by omega) hp (by omega)
      (Nat.prime_three.coprime_iff_not_dvd.mpr hd) with h1|h2
    · exact light_case safe hk' hp h1
    · exact heavy_case safe (by omega) hp h2
  · have he : k=1009 := by omega
    subst k
    exact Odd.impossible safe (Or.inr (Or.inl ⟨by decide,by decide⟩))

end Erdos176.Interior

#print axioms Erdos176.Interior.one_improved
