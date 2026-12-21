import Erdos176.Initial
import Erdos176.Goss.Small
import Erdos176.Goss.Variant
import Erdos176.Goss.Bounded
import Erdos176.Goss.Extended
import Erdos176.Goss.Certification
import Erdos176.Odd.Special
import Erdos176.Cycle.Bound
import Erdos176.Charges.Bound
import Erdos176.Quartic.Bound
import Erdos176.Period.Finite
import Erdos176.Boost.Aggregate
import Erdos176.Length
import Mathlib.Data.Nat.Sqrt

/-! Final statements. Only the values of f in the indicated initial interval matter. -/
namespace Erdos176
open Finset

def signExtend (f : ℕ → ℤ) (x : ℕ) : ℤ := if f x ^ 2 = 1 then f x else 1

lemma signExtend_sq (f : ℕ → ℤ) (x : ℕ) : signExtend f x ^ 2 = 1 := by
  unfold signExtend
  split <;> simp_all

lemma agree (N k a d : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ N → f i ^ 2 = 1)
    (ha : 0 < a) (hend : a + (k-1)*d ≤ N) :
    ap k (signExtend f) a d = ap k f a d := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
  simp [signExtend,hf _ (show 0 < a+i*d by omega) (by omega)]

theorem threshold_two (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ 2*k^2-3 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ 2*k^2-3 ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨a,d,ha,hd,he,h⟩ := two k hk _ (signExtend_sq f)
  rw [agree _ _ _ _ f hf ha he] at h
  exact ⟨a,d,ha,hd,he,h⟩

/-- The first term is the ceiling of 39 (k-1)² / 20. -/
def boundTwo (k : ℕ) := (39*(k-1)^2+19)/20+6*(k-1)+1

theorem threshold_two_improved (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ boundTwo k → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ boundTwo k ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨a,d,ha,hd,hl,h⟩ := Boost.improved q (by omega) _ (signExtend_sq f)
  have he : a+(q+1-1)*d ≤ boundTwo (q+1) := by
    simp only [boundTwo,Nat.add_sub_cancel]
    unfold Boost.cutoff at hl
    omega
  rw [agree _ _ _ _ f hf ha he] at h
  exact ⟨a,d,ha,hd,he,h⟩

/-- A quartic weight gives the ceiling of 9(k²-1)/5, minus one. -/
theorem threshold_two_quartic (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ Quartic.bound k → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ Quartic.bound k ∧ 2 ≤ |ap k f a d| := by
  obtain ⟨a,d,ha,hd,he,h⟩ := Quartic.two k hk _ (signExtend_sq f)
  rw [agree _ _ _ _ f hf ha he] at h
  exact ⟨a,d,ha,hd,he,h⟩

/-- A bound with sharp leading coefficient and additive error at most k/2. -/
theorem threshold_two_linear (k : ℕ) (hk : 2 ≤ k) :
    ForcesTwo (k^2+k/2) k := Four.all_lengths k hk

/-- The general k² + ⌊5√k⌋ bound for discrepancy two. -/
theorem threshold_two_stability (k : ℕ) (hk : 2 ≤ k) :
    ForcesTwo (k^2+Nat.sqrt (25*k)) k := Stability.square_all k hk

/-- Goss's conjectured bound under an arithmetic condition on k+1. -/
theorem goss_odd_divisor (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (hr : 1<r)
    (hor : r%2=1) (hd : r ∣ k+1) (hbig : 100*r^2 ≤ k) :
    ForcesTwo (k^2) k := Stability.odd_divisor k hk r hr hor hd hbig

theorem threshold_root (k : ℕ) (hk : 6 ≤ k) (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 ∧
        (k:ℤ) < ap k f a d ^ 2 := by
  obtain ⟨a,d,ha,hd,he,h⟩ := root_sharp k (Nat.sqrt k) hk
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)) _ (signExtend_sq f)
  have he' : a+(k-1)*d ≤ 2*k*(k+8)*(Nat.sqrt k+1)-1 := by omega
  rw [agree _ _ _ _ f hf ha he'] at h
  exact ⟨a,d,ha,hd,he',h⟩

/-- Explicit ceiling for the dyadic bound. -/
def repetitions (k L : ℕ) := (32*k*(Nat.sqrt k+2)+L-1)/L

lemma enough_repetitions (k L : ℕ) (hL : 0 < L) :
    32*k*(Nat.sqrt k+2) ≤ L*repetitions k L := by
  let m := 32*k*(Nat.sqrt k+2)+L-1
  have h1 := Nat.mod_lt m hL
  have h2 := Nat.div_add_mod m L
  change _ ≤ L*(m/L)
  unfold m at *
  omega

/-- Each admissible number L of dyadic scales supplies a finite bound.
Taking the largest such L saves a factor of order log k. -/
theorem threshold_multiscale (k L : ℕ) (hL : 0 < L) (hh : 3*2^L ≤ Nat.sqrt k)
    (f : ℕ → ℤ)
    (hf : ∀ i, 0 < i → i ≤ (k+2^L)*repetitions k L-1 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ (k+2^L)*repetitions k L-1 ∧
        (k:ℤ) < ap k f a d ^ 2 := by
  have h0 : 0 < 2^L := by positivity
  have ht := Nat.sqrt_le' k
  have ht' := Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt k))
  have hl := enough_repetitions k L hL
  have hk : 0 < k := by nlinarith
  have hr : 0 < repetitions k L := by
    by_contra hb
    rw [show repetitions k L = 0 by omega, Nat.mul_zero] at hl
    exact (not_lt_of_ge hl) (by positivity)
  obtain ⟨hb,hR⟩ := Many.long_enough k (Nat.sqrt k) L (repetitions k L) hh ht' hl
  obtain ⟨a,d,ha,hd,he,h⟩ := Many.many_shifts k (Nat.sqrt k) L (repetitions k L)
    hL hr ht ht' hh hb hR _ (signExtend_sq f)
  have he' : a+(k-1)*d ≤ (k+2^L)*repetitions k L-1 := by omega
  rw [agree _ _ _ _ f hf ha he'] at h
  exact ⟨a,d,ha,hd,he',h⟩

end Erdos176
#print axioms Erdos176.general
#print axioms Erdos176.threshold_two
#print axioms Erdos176.threshold_two_improved
#print axioms Erdos176.threshold_two_quartic
#print axioms Erdos176.threshold_two_linear
#print axioms Erdos176.threshold_two_stability
#print axioms Erdos176.goss_odd_divisor
#print axioms Erdos176.Goss.of_variant
#print axioms Erdos176.Goss.Pivots.replay_sound
#print axioms Erdos176.Goss.Pivots.Packed.certify_sound
#print axioms Erdos176.Goss.through39
#print axioms Erdos176.Odd.sufficient
#print axioms Erdos176.goss_large
#print axioms Erdos176.goss_from_158
#print axioms Erdos176.goss_from_152
#print axioms Erdos176.goss_by_divisibility
#print axioms Erdos176.goss_outside_six
#print axioms Erdos176.exact_mersenne_large
#print axioms Erdos176.threshold_root
#print axioms Erdos176.threshold_multiscale
