import Erdos176.Linear.Drift
import Erdos176.Linear.Matrix

/-! Endpoint mass in a square with the last row removed. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma to_energy (k L : ℕ) (f : ℕ → ℤ) :
    Stability.total k (fun a d => Z k f a d * outer k (e k f) L a d) =
      ∑ i ∈ range L, energy k f i := by
  simp only [outer,mul_sum]
  rw [total_sum k L (fun i a d => Z k f a d * ends k (e k f) i a d)]
  apply sum_congr rfl
  intro i _
  simp only [ends,mul_add,total_add,energy,read]

lemma weighted_square (k L : ℕ) (hl : 2*L ≤ k+1) (f : ℕ → ℤ) (c : ℤ) :
    2*c*(∑ i ∈ range L, energy k f i) ≤
      c^2 * Stability.total k (fun a d => (Z k f a d)^2)+matrixSum k (e k f) L := by
  rw [← to_energy,← square_eq_matrix k L hl]
  simp only [Stability.total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun a _ => ?_
  linarith only [sq_nonneg (c * Z k f a (t+1) - outer k (e k f) L a (t+1))]

lemma upper_slots (safe : Safe (size k) k f) (hk : 7 ≤ k)
    {M : ℕ} (hm : 1 ≤ M) (hl : M^4 ≤ k) :
    (∑ i ∈ range (M^2), energy k f i) ≤ 17*(M:ℤ)*k^4 := by
  have hv : (M^2)^2 ≤ k := by rw [← pow_mul];exact hl
  have hu : 2*M^2 ≤ k+1 := by nlinarith only [hv]
  have he := weighted_square k _ hu f (4*(M:ℤ)*k)
  have hz : Stability.total k (fun a d => (Z k f a d)^2) ≤ (k:ℤ)^3*4 := by
    refine total_bound (by omega) _ (by decide) fun a d => ?_
    have hb := abs_le.mp (Z_bound safe (by omega) a d)
    linarith only [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]
  have hu' := norm_estimate safe hk hu hv
  push_cast at hu'
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 8*M*k by positivity)
  linarith only [he,hu',mul_le_mul_of_nonneg_left hz (sq_nonneg (4*(M:ℤ)*k))]

theorem energy_bound (safe : Safe (size k) k f) (hk : 7 ≤ k)
    {M : ℕ} (hm : 1 ≤ M) (hl : M^4 ≤ k) :
    (M:ℤ)*energy k f 0 ≤ 100*(k:ℤ)^4 := by
  have hh (t : ℕ) (ht : t ≤ 4) : M^t ≤ k :=
    (Nat.pow_le_pow_right hm ht).trans hl
  have h (i : ℕ) (hi : i ∈ range (M^2)) :
      energy k f 0 - 50*(k:ℤ)^3*M^2 ≤ energy k f i := by
    have hu := (mem_range.mp hi).le
    have he : (i:ℤ) ≤ M^2 := by exact_mod_cast hu
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _)
      (drift_low safe hk (hu.trans (hh 2 (by decide))))
  have he := (sum_le_sum h).trans (upper_slots safe hk hm hl)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at he
  have hu : (M:ℤ)^3 ≤ k := by exact_mod_cast hh 3 (by decide)
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<M by omega)
  linarith only [he,mul_le_mul_of_nonneg_left hu (show 0 ≤ (M:ℤ)*k^3 by positivity),
    show 0 ≤ (M:ℤ)*k^4 by positivity]

end Erdos176.Linear
