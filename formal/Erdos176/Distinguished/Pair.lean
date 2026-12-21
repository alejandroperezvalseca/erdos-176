import Erdos176.Truncation.Cutoff

/-! Reserve the nearly balanced opposite columns at zero and the half-period. -/
namespace Erdos176.Distinguished
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation

lemma distinguished (hp : k+1=2*h) (hw : binary w) (ha : anti w h) :
    (h:ZMod (k+1)) ∈ initial w := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have he := ha 0
  rw [zero_add] at he
  rw [allowed,step2,double_h h hp,he]
  rcases hw 0 with hh|hh <;> omega

lemma a_step (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    |ap (k-1) f 0 (k+1)| ≤ 2 := by
  have he : 0+(k-1)*(k+1)<k^2 := by have := width_square hk;omega
  have hh := abs_le.mp (safe.small 0 (k+1) (by omega) he)
  have hg := ap_succ (k-1) 0 (k+1) f
  rw [Nat.sub_add_cancel hk] at hg
  rw [abs_le]
  rcases safe.sign (0+(k-1)*(k+1)) with e|e <;> omega

lemma b_step (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hp : k+1=2*h) :
    |ap (k-1) f h (k+1)| ≤ 4 := by
  have he : 0+(k-1)*(2*h)<k^2 := by rw [← hp];have := width_square hk;omega
  simpa only [zero_add,← hp] using paired safe hk 0 h (by omega) he

lemma diagonal_spread (hs : Period.Signs f) (hj : 2*j<k) (b : ℕ)
    {c : ℤ} (hc : |ap (k-1) f b (k+1)| ≤ c) :
    ((k:ℤ)-1-2*j)^2-(2*(j:ℤ)+c)^2 ≤ spread k j f b := by
  have he := Odd.shorten_estimate hs hj b
  have hu : |column k j f b| ≤ 2*(j:ℤ)+c := by
    rw [abs_le] at he hc ⊢
    omega
  have hx := mul_self_le_mul_self (abs_nonneg _) hu
  rw [← sq,sq_abs,← sq] at hx
  rw [spread,height_int hj]
  exact sub_le_sub_left hx _

def special (k j : ℕ) :=
  2*((k:ℤ)-1-2*j)^2-(2*(j:ℤ)+2)^2-(2*(j:ℤ)+4)^2

lemma special_le (safe : Safe (k^2) k f) (hp : k+1=2*h) (hj : 2*j<k) :
    special k j ≤ jointMass k h j f h := by
  have h0 := diagonal_spread safe.sign hj 0 (a_step safe (by omega))
  have h1 := diagonal_spread safe.sign hj h (b_step safe (by omega) hp)
  rw [jointMass,double_h h hp,mass,mass,val_cast h (by omega),ZMod.val_zero]
  unfold special
  linarith only [h0,h1]

end Erdos176.Distinguished
