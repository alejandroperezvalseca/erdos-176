import Erdos176.Linear.Moment

/-! A short second moment is too large on the transition steps. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def order (H : ℕ) := 1024*H^4

lemma Scale.order_ok (s : Scale k H) : 0<order H ∧ order H≤k+1 := by
  have hh := s.large
  have hp : (0:ℕ)<H := by omega
  have hv : (H:ℤ)^5≤k := s.power 5 (by decide)
  have he : 1024*(H:ℤ)^4≤k := by
    linarith only [hv,mul_le_mul_of_nonneg_right (show (1024:ℤ) ≤ H by omega)
      (show 0≤(H:ℤ)^4 by positivity)]
  unfold order
  exact ⟨by positivity,le_trans (by exact_mod_cast he) (Nat.le_succ k)⟩

lemma numerical (hH : 10000≤H) :
    10000*(order H:ℤ)+400000*(order H:ℤ)^2 < 4*(H:ℤ)^11 := by
  have hh : (10000:ℤ)^3 ≤ (H:ℤ)^3 :=
    pow_le_pow_left₀ (by decide) (by omega) _
  have hx : (H:ℤ)^4 ≤ (H:ℤ)^8 :=
    pow_le_pow_right₀ (by omega) (by decide)
  have h0 : (0:ℤ)<H := by omega
  simp only [order,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0≤(H:ℤ)^8 by positivity),
    hx,show 0<(H:ℤ)^8 by positivity]

variable [NeZero k] {h : ℕ}

lemma Model.lower (M : Model k m H h f) :
    8*(order H:ℤ)*(k:ℤ)^3 ≤
      (k:ℤ)*(∑ d, moment M.w (order H) d) + 4*(order H:ℤ)^3*defects M.R h M.w := by
  refine le_trans ?_ (M.moment_lower (order H))
  have he := mul_le_mul_of_nonneg_left M.many (show 0≤(H:ℤ)^4*k by positivity)
  have ht := mul_nonneg (show 0≤(H:ℤ)^8 by positivity) (triples_nonneg M.R h)
  simp only [order,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [he,ht]

lemma Model.impossible (M : Model k m H h f) : False := by
  let J := order H
  have hH := M.scale.large
  have hk := M.scale.seven
  have hJ : 0<J := M.scale.order_ok.1
  have hu := mul_le_mul_of_nonneg_left (M.moment_upper M.scale.order_ok.2)
    (Nat.cast_nonneg (α:=ℤ) k)
  have hl := mul_le_mul_of_nonneg_left M.lower (show 0≤(H:ℤ)^11 by positivity)
  have hd := mul_le_mul_of_nonneg_left M.periods (show 0≤(J:ℤ)^3 by positivity)
  have hp : ((k:ℤ)+1)^2 ≤ 4*(k:ℤ)^2 := by
    nlinarith only [show (1:ℤ)≤k by omega]
  have hw := mul_le_mul_of_nonneg_left hp (show 0≤(J:ℤ)*k*(H:ℤ)^11 by positivity)
  have hc := mul_lt_mul_of_pos_left (numerical hH) (show 0<(J:ℤ)*k^3 by positivity)
  linarith only [hu,hl,hd,hw,hc]

end Erdos176.Linear
