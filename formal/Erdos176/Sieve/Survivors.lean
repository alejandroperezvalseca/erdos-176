import Erdos176.Sieve.Fibres
import Erdos176.Sieve.PrimeCount

/-! Uncovered primes in the upper part of the interval avoid both forbidden classes. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

def covered (p : ℕ) :=
  ∃ H, 10000≤H ∧ H^100≤p ∧ ∃ r, 3≤r ∧ r%2=1 ∧ r ∣ p+1 ∧ r≤H

noncomputable instance coveredDecidable (p : ℕ) : Decidable (covered p) :=
  Classical.propDecidable _

noncomputable def exceptions (N : ℕ) := (pool N).filter (fun p => ¬covered p)
def level (t : ℕ) := (2^t)^2

lemma level_large (ht : 7≤t) : 10000 ≤ level t := by
  have he := Nat.pow_le_pow_right (by decide : 0<2) ht
  exact le_trans (by decide : 10000 ≤ (2^7)^2) (Nat.pow_le_pow_left he 2)

lemma survive (hz : 10000≤Z) (hp : p∈exceptions N) (hl : Z^100≤p) :
    survives Z p := by
  obtain ⟨hu,hh⟩ := mem_filter.mp hp
  have hq := (mem_filter.mp hu).2
  have hx : Z<p := by
    have hc := Nat.pow_lt_pow_right (show 1<Z by omega) (by decide : 1<100)
    rw [pow_one] at hc
    exact hc.trans_le hl
  intro q hq' h3 hZ
  constructor
  · intro hd
    rcases (Nat.dvd_prime hq).mp hd with he|he <;> omega
  intro hd
  have ho : q%2=1 := by
    by_contra! h
    have he : 2∣q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases (Nat.dvd_prime hq').mp he with he|he <;> omega
  exact hh ⟨Z,hz,hl,q,h3,ho,hd,hZ⟩

lemma high_count (ht : 7≤t) (hN : (level t+1)^4≤N+1) :
    ((exceptions N).filter (fun p => (level t)^100≤p)).card * t^2 ≤ 128*(N+1) := by
  have hz := level_large ht
  let A := (exceptions N).filter (fun p => (level t)^100≤p)
  have he : A ⊆ range (N+1) := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hu := upper (by omega : 1≤level t) hN he
    (fun p hp => survive hz (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have hm : (t:ℚ)^2 ≤ 64*mass (level t) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    rw [Nat.cast_succ]
    exact ample j
  have hh : (A.card:ℚ)*(t:ℚ)^2 ≤ 128*((N:ℚ)+1) := by
    rw [Nat.cast_succ] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) A.card)]
  exact_mod_cast hh

end Erdos176.Sieve
