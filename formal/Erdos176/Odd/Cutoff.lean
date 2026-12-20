import Erdos176.Odd.Scale

/-! An integer certificate depending only on the divisor and a proposed lower cutoff. -/
namespace Erdos176.Odd
open Finset Stability Center
open Four (Safe)
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {K a r L t : ℕ}

def totalPrice (K r a L : ℕ) :=
  ∑ j ∈ range L, share K a j*stripPrice K r j

def gap (K r a L t : ℕ) : ℤ :=
  3*(t:ℤ)*totalPrice K r a L-20*r*(a:ℤ)^2*(K:ℤ)^2*(16*t*(t-1:ℤ)+3*K)

lemma combine (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hk : K ≤ k) (hK : 150 ≤ K)
    (hl : ∀ j<L, 12*j≤K ∧ 0≤share K a j) :
    (k:ℤ)^5*totalPrice K r a L ≤
      r*(K:ℤ)^3*(20*(a:ℤ)^2*(k:ℤ)^2*budget k f) := by
  have hh := sum_le_sum (s:=range L) (fun j hj =>
    one_term safe hr ho hd hk hK (show 2*j<K by have := (hl j (mem_range.mp hj)).1;omega)
      (hl j (mem_range.mp hj)).2)
  rw [← mul_sum,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (rate_limit safe (by omega) (fun j hj => le_trans (hl j hj).1 hk) a) (by positivity))

lemma upper (safe : Safe (k^2) k f) (hk : K ≤ k) (hK : 150 ≤ K)
    (ht : 0<t) (ht' : 2*t ≤ K+1) :
    3*(t:ℤ)*K*budget k f ≤ (k:ℤ)^3*(16*t*(t-1:ℤ)+3*K) := by
  have hh := stability safe (by omega) t ht (by omega)
  have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℤ) K)
  have hd := mul_nonneg (sub_nonneg.mpr (show (K:ℤ)≤k by omega))
    (mul_nonneg (sq_nonneg (k:ℤ))
      (show 0≤16*(t:ℤ)*(t-1:ℤ) by exact mul_nonneg (by positivity) (by omega)))
  linarith only [he,hd,mul_nonneg (sq_nonneg (k:ℤ)) (Nat.cast_nonneg (α:=ℤ) K)]

theorem cutoff (safe : Safe (k^2) k f) (hr : 2 ≤ r) (ho : r%2=1)
    (hd : r ∣ k+1) (hk : K ≤ k) (hK : 150 ≤ K)
    (a L t : ℕ) (ht : 0<t) (ht' : 2*t≤K+1) (hs : 12*(L-1)≤K)
    (hc : 0≤share K a (L-1)) (h : 0<gap K r a L t) : False := by
  have hl (j : ℕ) (hj : j<L) : 12*j≤K ∧ 0≤share K a j := by
    refine ⟨by omega,hc.trans ?_⟩
    unfold share rate
    exact sub_le_sub (mul_le_mul_of_nonneg_left (by omega) (by positivity)) le_rfl
  have hx := mul_le_mul_of_nonneg_left (combine safe hr ho hd hk hK hl) (show 0≤3*(t:ℤ) by omega)
  have hy := mul_le_mul_of_nonneg_left (upper safe hk hK ht ht')
    (show 0≤20*(r:ℤ)*(K:ℤ)^2*(a:ℤ)^2*(k:ℤ)^2 by positivity)
  have hxk : 0 < k := by omega
  have hz := mul_pos (show (0:ℤ)<(k:ℤ)^5 by positivity) h
  unfold gap at hz
  linarith only [hx,hy,hz]

end Erdos176.Odd
