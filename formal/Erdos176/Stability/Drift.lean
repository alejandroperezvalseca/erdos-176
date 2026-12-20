import Erdos176.Stability.Slide

/-! Each slot close to an endpoint has large correlation with the (k+1)-term sum. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma total_add (k : ℕ) (g h : ℕ → ℕ → ℤ) :
    total k (fun a d => g a d + h a d) = total k g + total k h := by
  simp only [total, sum_add_distrib]

lemma diffZ (safe : Safe (k^2) k f) (hk : 1 ≤ k) (i : ℕ) :
    |(dotZ k f (i+1)-corr k f 0 (i+1)) - (dotZ k f i-corr k f k i)| ≤
      (k:ℤ)*(k-1) := by
  let G (a d : ℕ) := ap k f a d * slot f i a d
  have hh (a d : ℕ) (hd : 0<d) (_ : d<k) (he : a+(k-1)*d<k^2) : |G a d| ≤ 1 := by
    have hu := abs_le.mp (safe.small a d hd he)
    unfold G slot
    rcases safe.sign (a+i*d) with h|h <;> rw [h,abs_le] <;> simp only [mul_neg,mul_one] <;> omega
  have h1 : dotZ k f i = total k G + corr k f k i := by
    rw [dotZ,corr,← total_add]
    simp only [G,slot,ap_succ,add_mul]
  have h2 : dotZ k f (i+1) = total k (fun a d => G (a+d) d) + corr k f 0 (i+1) := by
    rw [dotZ,corr,← total_add]
    congr 1
    funext a d
    have he : ap (k+1) f a d = ap k f (a+d) d + f a := by
      rw [ap_succ,Period.step_move]
    simp only [G,slot,he,zero_mul,add_zero,show a+(i+1)*d=a+d+i*d by ring]
    ring
  rw [h1,h2,add_sub_cancel_right,add_sub_cancel_right]
  exact slide hk G hh

lemma drift_step (safe : Safe (k^2) k f) (i : ℕ) (hi : i<k) :
    drift k f i - 4*(k:ℤ)^2 ≤ drift k f (i+1) := by
  have h1 := (abs_le.mp (diffZ safe (by omega) i)).1
  have h2 := (abs_le.mp (diffZ safe (by omega) (k-(i+1)))).2
  rw [show k-(i+1)+1=k-i by omega] at h2
  have h3 := (anchor safe (i+1) (by omega) (by omega)).1
  have h4 := (anchor safe (k-i) (by omega) (by omega)).2
  simp only [twin,Nat.sub_zero,Nat.sub_sub_self hi.le] at h3 h4
  unfold drift
  linarith

lemma start_bound (safe : Safe (k^2) k f) (hk : 1 ≤ k) (a d : ℕ)
    (hd : 0 < d) (he : a+k*d<k^2) :
    ap (k+1) f a d ^ 2 ≤
      ap (k+1) f a d * f a + ap (k+1) f a d * f (a+k*d) := by
  have h0 : k*d=(k-1)*d+d := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have h1 := Period.ap_sq_le_one (safe.small a d hd (by omega))
  have h2 := Period.ap_sq_le_one (safe.small (a+d) d hd (by omega))
  have e1 : ap k f a d=ap (k+1) f a d-f (a+k*d) := by rw [ap_succ]; ring
  have e2 : ap k f (a+d) d=ap (k+1) f a d-f a := by
    rw [ap_succ,← Period.step_move]; ring
  rw [e1] at h1
  rw [e2] at h2
  rcases safe.sign a with h|h <;> rcases safe.sign (a+k*d) with g|g <;>
    rw [h,g] <;> rw [g] at h1 <;> rw [h] at h2 <;> linarith only [h1,h2]

lemma base_drift (safe : Safe (k^2) k f) (hk : 1 ≤ k) : budget k f ≤ drift k f 0 := by
  rw [drift,dotZ,dotZ,← total_add]
  unfold budget total
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro a ha
  rw [mem_range] at ht ha
  have he := width_eq (k:=k) (t+1) (by omega)
  simpa only [slot,zero_mul,add_zero,Nat.sub_zero] using
    start_bound safe hk a (t+1) (by omega) (by omega)

lemma drift_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) :
    budget k f-4*(k:ℤ)^2*i ≤ drift k f i := by
  induction i with
  | zero => simpa using base_drift safe hk
  | succ i ih =>
    push_cast
    linarith only [drift_step safe i (by omega), ih (by omega)]

end Erdos176.Stability
