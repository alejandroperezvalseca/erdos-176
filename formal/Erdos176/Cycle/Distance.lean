import Erdos176.Cycle.Approx
import Mathlib.Data.Nat.Sqrt

/-! The periodic approximation differs from the first k²-1 positions at most k²/200 times. -/
namespace Erdos176.Cycle
open Finset Four Stability
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma pair_estimate (safe : Safe (k^2) k f) (hk : 2 ≤ k) {h : ℕ} (hp : k+1=2*h)
    (i : ℕ) (hi : i<h) :
    2*((k:ℤ)-1)*(misses k (model k h f) f i+misses k (model k h f) f (h+i)) ≤
      loss k f i+loss k f (h+i)+8 := by
  have hh (j : ℕ) : |col k f j| ≤ (k:ℤ)-1 := by
    simpa only [col,Nat.cast_sub (show 1≤k by omega),Nat.cast_one] using
      Period.step_le safe.sign (k-1) j (k+1)
  have he := interlaced safe hk 2 h i (by decide) (by omega) hp.symm hi
  have hsum : |col k f i + col k f (h+i)| ≤ 4 := by
    simpa [col,sum_range_succ,add_comm i h] using he
  have est := vote_optimal _ _ _ (hh i) (hh (h+i)) hsum
  have e1 := misses_eq safe.sign (model_binary k h f) (by omega) i
  have e2 := misses_eq safe.sign (model_binary k h f) (by omega) (h+i)
  rw [at_first hp i hi] at e1
  rw [at_second hp i hi] at e2
  unfold best at e1 e2
  unfold col at e1 e2 est
  unfold loss
  linarith only [est,congrArg (fun z : ℤ => z*((k:ℤ)-1)) e1,
    congrArg (fun z : ℤ => z*((k:ℤ)-1)) e2]

lemma distance_loss (safe : Safe (k^2) k f) (hk : 2 ≤ k) {h : ℕ} (hp : k+1=2*h) :
    2*((k:ℤ)-1)*distance k (model k h f) f ≤
      (∑ i ∈ range (k+1), loss k f i) + 8*h := by
  have he := sum_le_sum (s:=range h) (fun i hi => pair_estimate safe hk hp i (mem_range.mp hi))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  rw [distance_split]
  have hx : k+1=h+h := by omega
  have split (g : ℕ → ℤ) :
      (∑ i ∈ range (k+1), g i) = (∑ i ∈ range h, g i)+∑ i ∈ range h, g (h+i) := by
    rw [hx,sum_range_add]
  rw [split,split (loss k f)]
  linarith only [he]

lemma model_limit (safe : Safe (k^2) k f) (hk : 1000000 ≤ k) (ho : k%2=1)
    {h : ℕ} (hp : k+1=2*h) : 200*distance k (model k h f) f ≤ (k:ℤ)^2 := by
  let m := Nat.sqrt (25*k)+1
  have h1 : 25*k ≤ m^2 := by
    unfold m
    rw [sq]
    exact (Nat.lt_succ_sqrt _).le
  have h2 : 190*m ≤ k := by
    have hu := Nat.sqrt_le (25*k)
    unfold m
    by_contra hb
    have he : k-190 ≤ 190*Nat.sqrt (25*k) := by omega
    have h3 := Nat.mul_self_le_mul_self he
    have he' : (k-190)*(k-190) + 380*k=k*k+190*190 := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 190 ≤ k by omega)
      rw [hx,Nat.add_sub_cancel_left]
      ring
    nlinarith
  have ha := loss_estimate safe (by omega) ho m h1 (by omega)
  have hb := distance_loss safe (by omega) hp
  have h3 : 190*(m:ℤ) ≤ k := by exact_mod_cast h2
  have h4 : 1000000 ≤ (k:ℤ) := by omega
  have h5 : 2*(h:ℤ) = k+1 := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k-1 by omega)
  linarith only [ha,hb,h4,h5,
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (k:ℤ)),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg (k:ℤ)),sq_nonneg ((k:ℤ)-1)]

end Erdos176.Cycle
