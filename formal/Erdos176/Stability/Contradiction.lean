import Erdos176.Stability.Votes

/-! Two applications of the stability estimate at and just above k². -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma divisor_impossible (safe : Safe (k^2) k f) (hk : 2 ≤ k) (ho : k%2=1)
    (r : ℕ) (hr : 1<r) (hor : r%2=1) (hd : r ∣ k+1) (hbig : 100*r^2 ≤ k) : False := by
  obtain ⟨s,hp⟩ := hd
  have hs : 0 < s := by
    by_contra hb
    rw [show s=0 by omega,mul_zero] at hp
    omega
  have hm : 2*(s/2)=s := by
    have := congrArg (fun z : ℕ => z%2) hp
    dsimp at this
    rw [Nat.mul_mod,hor,one_mul] at this
    omega
  have h1 : 25*k ≤ (s/2)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*r^2 by positivity)
    have h := Nat.mul_le_mul_right k hbig
    have he : 4*r^2*(s/2)^2=(k+1)^2 := by
      rw [hp]
      calc
        _ = (r*(2*(s/2)))^2 := by ring
        _ = _ := by rw [hm]
    rw [he]
    nlinarith
  have h2 : s/2 ≤ 5*k := by
    have := Nat.mul_le_mul_right s (show 1 ≤ r by omega)
    rw [one_mul] at this
    omega
  have h3 := loss_estimate safe (by omega) ho (s/2) h1 h2
  have h4 := divisor_loss safe hk r s hr hor hs hp.symm
  have he : 2*((s/2:ℕ):ℤ)=s := by exact_mod_cast hm
  have hx : 15*((k:ℤ)-1)*(k-1-2*r:ℤ) ≤ 14*(k:ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<s by omega)
    linarith only [h3,h4,congrArg (fun z : ℤ => z*(k:ℤ)^2) he]
  have hsize : 100*(r:ℤ) ≤ k := by
    have h : 100*r ≤ k := by nlinarith
    exact_mod_cast h
  have hr' : 2 ≤ (r:ℤ) := by omega
  nlinarith only [hx,hsize,hr',mul_le_mul_of_nonneg_right hsize
    (Nat.cast_nonneg (α:=ℤ) k)]

lemma extra_impossible (hk : 101 ≤ k) (ho : k%2=1) (t : ℕ) (ht : t < k/2)
    (h1 : 25*k ≤ (t+1)^2) (safe : Safe (k^2+t) k f) : False := by
  have hu := loss_estimate (subword safe (k^2) (by omega)) (by omega) ho (t+1) h1 (by omega)
  have hl := extra_columns t safe (by omega) ho ht
  have hh : 14*(k:ℤ)^2 < 15*(((k:ℤ)-1)^2-10) := by
    have hx : (101:ℤ) ≤ k := by omega
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hh (show 0 < (t:ℤ)+1 by omega)
  rw [Nat.cast_add,Nat.cast_one] at hu
  linarith only [hu,hl,hmul]

end Erdos176.Stability
