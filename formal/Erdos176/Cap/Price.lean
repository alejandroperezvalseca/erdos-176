import Erdos176.Cap.Mass

/-! Column variance bounds the cost of a failed test, truncated at one quarter of the period. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def unitCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  min (4*misses k w f d.val) ((k:ℤ)+1)

def bill (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :=
  ∑ d, unitCost k w f d

variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma price_pos (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (d : ZMod (k+1)) :
    0 ≤ unitCost k w f d := by
  have := misses_nonneg w f d.val
  unfold unitCost
  omega

lemma nearest_half (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (i : ℕ)
    (hi : i<h) :
    2*misses k (model k h f) f i ≤ (k:ℤ)+1 ∧
    2*misses k (model k h f) f (h+i) ≤ (k:ℤ)+1 := by
  have he := interlaced safe hk 2 h i (by decide) (by omega) hp.symm hi
  have hh : |col k f i+col k f (h+i)| ≤ 4 := by
    simpa [col,sum_range_succ,add_comm i h] using he
  rw [abs_le] at hh
  have h1 := misses_eq safe.sign (model_binary k h f) (by omega) i
  have h2 := misses_eq safe.sign (model_binary k h f) (by omega) (h+i)
  rw [at_first hp i hi] at h1
  rw [at_second hp i hi] at h2
  unfold best vote at h1 h2
  split at h1 <;> simp at h2 <;> omega

lemma price_variance (m p : ℤ) (hp : 8 ≤ p) (hm : 0 ≤ m) (hu : 2*m ≤ p) :
    (3*p-8)*min (4*m) p ≤ 16*m*(p-2-m) := by
  rcases le_total (4*m) p with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    linarith only [mul_nonneg (show 0≤4*m-p by omega) (show 0≤3*p-8-4*m by omega)]

lemma price_column (safe : Safe (k^2) k f) (hk : 7 ≤ k) (hp : k+1=2*h)
    (i : ℕ) (hi : i<k+1) :
    (3*((k:ℤ)+1)-8)*unitCost k (model k h f) f i ≤ 4*loss k f i := by
  have h1 : 2*misses k (model k h f) f i ≤ (k:ℤ)+1 := by
    by_cases h : i<h
    · exact (nearest_half safe (by omega) hp i h).1
    · have h2 := (nearest_half safe (by omega) hp (i-((k+1)/2)) (by omega)).2
      rwa [show _+(i-((k+1)/2))=i by omega] at h2
  have he := misses_eq safe.sign (model_binary k h f) (by omega) i
  have hu := price_variance _ _ (by omega) (misses_nonneg _ _ _) h1
  rw [unitCost,val_cast _ hi]
  change _ ≤ 4*(((k:ℤ)-1)^2 - col k f i ^ 2)
  have h2 := congrArg (fun x : ℤ => (((k:ℤ)-1)-x)^2) he
  rcases model_binary k h f i with hi'|hi' <;> rw [hi'] at h2 <;> linarith only [hu,h2]

lemma bill_limit (safe : Safe (k^2) k f) (hk : 7 ≤ k) (hp : k+1=2*h) (ho : k%2=1) :
    (3*((k:ℤ)+1)-8)*bill k (model k h f) f ≤ 8*budget k f := by
  have hh := sum_le_sum (s:=range (k+1)) (fun i hi =>
    price_column safe hk hp i (mem_range.mp hi))
  rw [← mul_sum,← mul_sum,sum_range_cycle] at hh
  unfold bill
  linarith only [hh,loss_total safe.sign (by omega) ho]


end Erdos176.Cap
