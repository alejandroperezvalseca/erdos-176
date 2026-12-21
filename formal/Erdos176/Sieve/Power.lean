import Erdos176.Sieve.Density

/-! Choose the largest admissible H and express the error without real powers. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

lemma optimise (hp : covered p) :
    ∃ H, 10000≤H ∧ H^100≤p ∧ p<(H+1)^100 ∧
      ∃ r, 3≤r ∧ r%2=1 ∧ r ∣ p+1 ∧ r≤H := by
  obtain ⟨x,hx,hp,r,hr,ho,hd,hu⟩ := hp
  let F (i : ℕ) := i^100≤p
  let H := Nat.findGreatest F p
  have he : x≤p := (Nat.le_self_pow (by decide : 100≠0) x).trans hp
  have ht : x≤H := Nat.le_findGreatest (P:=F) he hp
  have hl : H^100≤p := Nat.findGreatest_spec (P:=F) he hp
  refine ⟨H,hx.trans ht,hl,?_,r,hr,ho,hd,hu.trans ht⟩
  by_contra! h
  have hv : H+1≤p := (Nat.le_self_pow (by decide : 100≠0) _).trans h
  exact Nat.findGreatest_is_greatest (P:=F) (Nat.lt_succ_self H) hv h

lemma power_estimate {H : ℕ} (hH : 10000≤H) (hl : H^100≤p) (hu : p<(H+1)^100)
    (he : e≤(p-1)/H+1) : e^100≤4^100*p^99 := by
  have hx : H≤p := (Nat.le_self_pow (by decide : 100≠0) _).trans hl
  have hh : e*H ≤ 2*p := by
    have hc := Nat.mul_le_mul_right H he
    rw [Nat.succ_mul] at hc
    have := Nat.div_mul_le_self (p-1) H
    omega
  have ht := Nat.pow_le_pow_left hh 100
  rw [mul_pow,mul_pow,show p^100=p^99*p from pow_succ _ _] at ht
  have hp := hu.le.trans (Nat.pow_le_pow_left (by omega : H+1≤2*H) 100)
  rw [mul_pow] at hp
  apply Nat.le_of_mul_le_mul_right _ (show 0<H^100 by positivity)
  refine ht.trans ?_
  calc
    _ ≤ 2^100*(p^99*(2^100*H^100)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = 4^100*p^99*H^100 := by ring

end Erdos176.Sieve
