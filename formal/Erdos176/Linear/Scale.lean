import Erdos176.Linear.Odd

/-! Numerical estimates used with a divisor r at most H. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

structure Scale (k H : ℕ) : Prop where
  large : 10000≤H
  length : H^100≤k

variable {A B D W X : ℤ}

lemma Scale.power (h : Scale k H) (i : ℕ) (hi : i≤100) :
    (H:ℤ)^i ≤ k := by
  have := h.large
  exact_mod_cast (Nat.pow_le_pow_right (by omega : 1≤H) hi).trans h.length

lemma Scale.seven (h : Scale k H) : 7≤k := by
  have hu := h.power 1 (by decide)
  rw [pow_one] at hu
  have := h.large
  omega

lemma Scale.forty (h : Scale k H) : 40*(H:ℤ) ≤ k := by
  have := h.large
  have hu : (40:ℤ)≤H := by omega
  linarith only [h.power 2 (by decide),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℤ) H)]

lemma Scale.rare (h : Scale k H) (hd : 0≤D) (he : (H:ℤ)^12*D≤500*(k:ℤ)^2) :
    8*(H:ℤ)*D≤(k:ℤ)^2 := by
  have := h.large
  have ht : 4000*(H:ℤ) ≤ (H:ℤ)^12 := by
    have hh : (H:ℤ)^2≤(H:ℤ)^12 :=
      pow_le_pow_right₀ (by omega) (by decide)
    linarith only [hh,mul_le_mul_of_nonneg_right (show (4000:ℤ)≤H by omega)
      (Nat.cast_nonneg (α:=ℤ) H)]
  linarith only [mul_le_mul_of_nonneg_right ht hd,he]

lemma Scale.pure (h : Scale k H) (hd : 0≤D) (ha : 0≤A)
    (he : (H:ℤ)^12*D≤500*(k:ℤ)^2) (hr : r≤H)
    (ho : ((k:ℤ)+1)*k ≤ (r:ℤ)*(((k:ℤ)+1)*(5+2*A)+2*D)) :
    (k:ℤ) ≤ 4*H*A := by
  have hm := ho.trans (mul_le_mul_of_nonneg_right (show (r:ℤ)≤H by omega) (by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k+1 by omega)
  linarith only [hm,h.rare hd he,
    mul_le_mul_of_nonneg_right h.forty (show 0≤(k:ℤ)+1 by positivity),
    Nat.cast_nonneg (α:=ℤ) k,sq_nonneg (k:ℤ)]

lemma Scale.buffer (h : Scale k H) (he : (H:ℤ)^12*D≤500*(k:ℤ)^2) :
    (H:ℤ)^12*(10*((k:ℤ)+1)+4*D) ≤ 2200*(k:ℤ)^2 := by
  have hk' : (k:ℤ)≤(k:ℤ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2≠0) k
  have ht := h.power 12 (by decide)
  linarith only [he,ht,hk',sq_nonneg (k:ℤ),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℤ) k)]

lemma Scale.divide (h : Scale k H) (hb : (k:ℤ) ≤ B*H) (ht : 0≤W)
    (he : (H:ℤ)^12*(B*X) ≤ W*(k:ℤ)^2) : (H:ℤ)^11*X ≤ W*k := by
  have := h.seven
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<B*H by omega)
  linarith only [he,mul_le_mul_of_nonneg_left hb (show 0≤W*k by positivity)]

lemma Scale.word (h : Scale k H) (hm : m≤k) (hx : k≤m*H)
    (hd : 0≤D) (he : (H:ℤ)^12*D≤500*(k:ℤ)^2)
    (hu : (m:ℤ)*W≤2*m+2*D) : (H:ℤ)^11*W≤2200*(k:ℤ) := by
  apply h.divide (B:=m) (by exact_mod_cast hx) (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.buffer he)
  omega

lemma Scale.mean (h : Scale k H) (hb : (k:ℤ)≤B*H)
    (he : (H:ℤ)^12*D≤500*(k:ℤ)^2) (hw : (H:ℤ)^11*W≤2200*(k:ℤ))
    {c : ℤ} (hc : 0≤c)
    (hu : B*X≤c*(10*((k:ℤ)+1)+4*D+B*W)) :
    (H:ℤ)^11*X ≤ 4400*c*k := by
  have hv : (H:ℤ)^11*(X-c*W) ≤ c*2200*k := by
    apply h.divide hb (by positivity)
    have ht : B*(X-c*W) ≤ c*(10*((k:ℤ)+1)+4*D) := by linarith only [hu]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0≤(H:ℤ)^12 by positivity),
      mul_le_mul_of_nonneg_left (h.buffer he) hc]
  linarith only [hv,mul_le_mul_of_nonneg_left hw hc]

end Erdos176.Linear
