import Erdos176.Linear.Anchor
import Erdos176.Linear.Slide
import Erdos176.Linear.Window

/-! Telescope two successive slots, charging only progressions that use the omitted row. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def edgeTerm (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  Stability.total k (fun a d => slot f i a d * slot (e k f) j a d)

def entry (k : ℕ) (f : ℕ → ℤ) (i a d : ℕ) :=
  S k f a d * slot (e k f) i a d

def remnant (k : ℕ) (f : ℕ → ℤ) (i a d : ℕ) :=
  (Z k f a d - f a - S k f (a+d) d)*slot (e k f) (i+1) a d -
  (Z k f a d - f (a+k*d) - S k f a d)*slot (e k f) i a d

lemma residual_bound (safe : Safe (size k) k f) (hk : 1 ≤ k) (i : ℕ) :
    |Stability.total k (remnant k f i)| ≤ (k:ℤ)^2*(8*k) := by
  apply bad_row hk _ (by positivity)
  · intro a d hd _ ha
    obtain ⟨hl,hr⟩ := endpoint hk f hd ha
    simp only [remnant,show Z k f a d-f a-S k f (a+d) d=0 by linarith only [hl],
      show Z k f a d-f (a+k*d)-S k f a d=0 by linarith only [hr],zero_mul,sub_self]
  intro a d hd _
  by_cases ha : a+k*d<size k
  · obtain ⟨hl,hr⟩ := endpoint hk f hd ha
    simp only [remnant,show Z k f a d-f a-S k f (a+d) d=0 by linarith only [hl],
      show Z k f a d-f (a+k*d)-S k f a d=0 by linarith only [hr],zero_mul,sub_self,abs_zero]
    positivity
  have he (x y j : ℕ) :
      |(Z k f a d - f x - S k f y d)*slot (e k f) j a d| ≤ 2*(2*(k:ℤ)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ (e_abs safe.sign _ _) (abs_nonneg _) (by decide)
    rw [Z,if_neg (by tauto : ¬ (0<d ∧ a+k*d<size k)),abs_le]
    have := safe.sign x
    have := abs_le.mp (S_bound safe y d)
    omega
  unfold remnant
  refine (abs_sub _ _).trans ?_
  linarith only [he a (a+d) (i+1),he (a+k*d) a i]

lemma drift_one (safe : Safe (size k) k f) (hk : 1 ≤ k) (i : ℕ) :
    |read k f (i+1) - read k f i - (edgeTerm k f 0 (i+1)-edgeTerm k f k i)| ≤
      10*(k:ℤ)^3 := by
  have he := residual_bound safe hk i
  have ht := slide_scaled (v:=2*k) hk (entry k f i) (fun a d => by
    rw [entry,abs_mul]
    simpa only [one_mul] using mul_le_mul (S_bound safe a d)
      (e_abs safe.sign k (a+i*d)) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1))
  have hh : read k f (i+1) - read k f i - (edgeTerm k f 0 (i+1)-edgeTerm k f k i) =
      Stability.total k (remnant k f i) +
        (Stability.total k (fun a d => entry k f i (a+d) d) - Stability.total k (entry k f i)) := by
    simp only [read,edgeTerm,Stability.total,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
    simp only [remnant,entry,slot,zero_mul,add_zero,show ∀ d : ℕ, a+(i+1)*d=a+d+i*d by
      intro d;ring]
    ring
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  linarith only [he,ht,sq_nonneg (k:ℤ)]

lemma drift_next (safe : Safe (size k) k f) (hk : 7 ≤ k) (hi : i<k) :
    energy k f i-50*(k:ℤ)^3 ≤ energy k f (i+1) := by
  have he := (abs_le.mp (drift_one safe (by omega) i)).1
  have ht := (abs_le.mp (drift_one safe (by omega) (k-(i+1)))).2
  have hf (j : ℕ) (hl : 0<j) (hu : j ≤ k) :
      |edgeTerm k f 0 j+edgeTerm k f k (k-j)| ≤ 12*(k:ℤ)^3 := by
    simpa only [mul_one] using face_abs safe hk hl hu (v:=f) zero_le_one
      (fun a => (sign_abs safe.sign a).le)
  rw [show k-(i+1)+1=k-i by omega] at ht
  have h1 := (abs_le.mp (hf (i+1) (by omega) (by omega))).1
  have h2 := (abs_le.mp (hf (k-i) (by omega) (by omega))).2
  rw [Nat.sub_sub_self hi.le] at h2
  unfold energy
  linarith only [he,ht,h1,h2,show 0 ≤ (k:ℤ)^3 by positivity]

lemma drift_low (safe : Safe (size k) k f) (hk : 7 ≤ k) (hi : i≤k) :
    energy k f 0 - 50*(k:ℤ)^3*i ≤ energy k f i := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    linarith only [ih (by omega),drift_next safe hk (show i<k by omega)]

end Erdos176.Linear
