import Erdos176.Variation
import Erdos176.Intervals

namespace Erdos176

lemma diag_diff (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (n:ℤ)*(diagonal n - diagonal (n-k)) ≤ 3*k*diagonal n := by
  have hd := diag_mass n
  have he := diag_mass (n-k)
  rw [Nat.cast_sub hn] at he
  have h1 : (1:ℤ) ≤ k := by omega
  have h2 : (k:ℤ) ≤ n := by omega
  have h3 : 0 ≤ 3*(n:ℤ)*k-(k:ℤ)^2-2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Int.natCast_nonneg k)]
  have h4 := mul_nonneg (mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg k)) h3
  have hs : 6*(3*(k:ℤ)*diagonal n - n*(diagonal n-diagonal (n-k))) =
      (n:ℤ)*k*(3*n*k-(k:ℤ)^2-2) := by
    calc
      _ = 3*(k:ℤ)*(6*diagonal n) - n*(6*diagonal n-6*diagonal (n-k)) := by ring
      _ = _ := by rw [hd,he]; ring
  linarith only [hs,h4]

lemma error_bound (n k t : ℕ) (hk : 1 ≤ k) (hn : k ≤ n)
    (ht : 2*(k:ℤ)^3 ≤ (n:ℤ)*(t+1 : ℤ)) :
    2*(k:ℤ)^3*(diagonal n - diagonal (n-k)) ≤ 3*k*((t:ℤ)+1)*diagonal n := by
  have h1 := mul_le_mul_of_nonneg_left (diag_diff n k hk hn)
    (show 0 ≤ 2*(k:ℤ)^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (show 0 ≤ 3*(k:ℤ) by positivity) (diag_nonneg n))
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<n by omega)
  linarith only [h1,h2]

/-- Every length k ≥ 6 admits a k-progression with squared sum strictly larger than k
in the first 2*k*(k+8)*(t+1)-1 positions, whenever k < (t+1)^2.
In particular one can take t = floor(sqrt k). -/
theorem root_sharp (k t : ℕ) (hk : 6 ≤ k) (ht : k < (t+1)^2)
    (f : ℕ → ℤ) (hf : ∀ u, f u ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d < 2*k*(k+8)*(t+1) ∧ (k:ℤ) < ap k f a d ^ 2 := by
  let R := 2*(k+8)*(t+1)
  let n := k*R
  have he : n = 2*k*(k+8)*(t+1) := by unfold n R; ring
  have hr : 0 < R := by unfold R; positivity
  have hn : k ≤ n := Nat.le_mul_of_pos_right _ hr
  have hn0 : 0 < n := by omega
  have hk1 : 1 ≤ k := by omega
  have ht' : 2*(k:ℤ)^3 ≤ (n:ℤ)*(t+1:ℤ) := by
    have h : (k:ℤ) < ((t:ℤ)+1)^2 := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 2*(k:ℤ)^2 by positivity)
    rw [he]
    push_cast
    linarith only [h',show 0 ≤ 16*(k:ℤ)*((t:ℤ)+1)^2 by positivity]
  by_contra hb
  have hs : Small n k f := by
    intro a d ha hd hl
    exact le_of_not_gt fun h => hb ⟨a,d,ha,hd,by rwa [← he],h⟩
  have hA : ((k:ℤ)+8)*((t:ℤ)+1)*diagonal n < amount n k := by
    have h := strict_mass k R (by omega) hr
    change ((R:ℤ)-2)*diagonal n < 4*(total n k-diagonal n) at h
    have hR : (R:ℤ) = 2*((k:ℤ)+8)*((t:ℤ)+1) := by unfold R; push_cast; ring
    rw [hR] at h
    unfold amount
    linarith only [h]
  have h1 := mul_lt_mul_of_pos_left hA (show 0 < (k:ℤ)-2 by omega)
  have h2 := error_bound n k t hk1 hn ht'
  have h3 := var_lower n k hk1 hn f hf hs
  have h4 := mul_le_mul_of_nonneg_left (var_upper n k t hn0 (by omega) ht f hf hs)
    (Int.natCast_nonneg k)
  have h5 := mul_nonneg (show 0 ≤ 3*(k:ℤ)-16 by omega)
    (mul_nonneg (show (0:ℤ) ≤ (t:ℤ)+1 by omega) (diag_nonneg n))
  linarith only [h1,h2,h3,h4,h5]

end Erdos176
