import Erdos176.Charge

/-! Sum the lower and upper estimates over all powers of two. -/
namespace Erdos176.Many
open Finset

lemma dyad_mono (L : ℕ) {g g' : ℕ → ℤ}
    (h : ∀ i, i ≤ 2^L → g i ≤ g' i) : dyad L g ≤ dyad L g' := by
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)

lemma dyad_mul (L : ℕ) (g : ℕ → ℤ) (c : ℤ) :
    dyad L (fun h => c*g h) = c*dyad L g := by
  rw [dyad,dyad,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma dyad_comm (L n : ℕ) (g : ℕ × ℕ → ℕ → ℤ) :
    dyad L (fun h => ∑ x ∈ box n, g x h) = ∑ x ∈ box n, dyad L (g x) := by
  simp only [dyad,mul_sum]
  exact sum_comm

lemma all_lower (n q k L : ℕ) (hq : 1 ≤ q) (hn : q ≤ n) (hk : 0 < k)
    (hh : 2^L ≤ k) (hqh : k+2^L ≤ q)
    (hc : ∀ h : ℕ, h ≤ 2^L → 2*(h:ℤ)*cap n q k ≤ k*amount n q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) :
    (L:ℤ)*2^L*amount n q ≤ 4*dyad L (energy n q k f) := by
  have he : dyad L (fun h => amount n q * (h:ℤ)) ≤
      dyad L (fun h => 2 * energy n q k f h) := by
    apply dyad_mono
    intro h hh'
    rw [mul_comm]
    exact energy_lower n q k h hq hn hk (by omega) (by omega) (hc h hh') f hf hs
  rw [dyad_mul,dyad_mul] at he
  linarith only [he,congrArg (amount n q * ·) (dyad_id L)]

lemma all_upper (n q k t L : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (ht : t^2 ≤ k) (ht' : k < (t+1)^2) (hh : 3*2^L ≤ t) (hqh : k+2^L ≤ q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) :
    (t:ℤ)*dyad L (energy n q k f) ≤ 4*2^L*(k:ℤ)*(k-1 : ℤ)*diagonal n := by
  have hu : dyad L (energy n q k f) ≤
      dyad L (fun h => 2*∑ x ∈ box n, wt n (k-1) x * charge (radius k t f x) h) := by
    apply dyad_mono
    intro h hh'
    exact energy_upper n q k t h (by omega) ht' (by omega) f hf hs
  rw [dyad_mul,dyad_comm L n (fun x h => wt n (k-1) x * charge (radius k t f x) h)] at hu
  simp_rw [dyad_mul] at hu
  have hh1 : (t:ℤ)*(∑ x ∈ box n, wt n (k-1) x * dyad L (charge (radius k t f x))) ≤
      4*2^L * (∑ x ∈ box n, wt n (k-1) x * deficit k f x) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro x _
    have h1 := mul_le_mul_of_nonneg_left (envelope' L _ (radius_nonneg k t f x))
      (Int.natCast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left (radius_deficit k t ht f x)
      (show (0:ℤ) ≤ 4*2^L by positivity)
    rw [mul_left_comm,mul_left_comm (4*2^L:ℤ)]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _ _)
    linarith only [h1,h2]
  have hD : 2*(∑ x ∈ box n, wt n (k-1) x * deficit k f x) ≤
      (k:ℤ)*(k-1:ℤ)*diagonal n := by
    have hc : k-1+1=k := by omega
    have he := deficit_sum n (k-1) hn (by omega) f hf (by rwa [hc])
    rw [hc, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,sub_add_cancel] at he
    exact he
  linarith only [hh1, mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg t),
    mul_le_mul_of_nonneg_left hD (show (0:ℤ) ≤ 4*2^L by positivity)]

lemma necessary (n q k t L : ℕ) (hq : 1 ≤ q) (hn : q ≤ n) (hk : 2 ≤ k)
    (ht : t^2 ≤ k) (ht' : k < (t+1)^2) (hh : 3*2^L ≤ t) (hqh : k+2^L ≤ q)
    (hL : 2^L ≤ k) (hc : ∀ h : ℕ, h ≤ 2^L → 2*(h:ℤ)*cap n q k ≤ k*amount n q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) :
    (L:ℤ)*t*amount n q ≤ 16*(k:ℤ)*(k-1:ℤ)*diagonal n := by
  have h1 := all_lower n q k L hq hn (by omega) hL hqh hc f hf hs
  have h2 := all_upper n q k t L (by omega) hk ht ht' hh hqh f hf hs
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^L by positivity)
  linarith only [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg t),h2]

end Erdos176.Many
