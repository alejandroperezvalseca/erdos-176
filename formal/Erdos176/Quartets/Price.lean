import Erdos176.Quartets.Total

/-! An integer price for the truncated count on all four ranges of the pair total. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def rate (p a : ℤ) := min (36*p*(p-2*a)) (5*(7*p^2-8*p*a-16*a^2))

lemma rate_ge {p a : ℤ} (ha : 0 ≤ a) (hp : 4*a ≤ p) : 0 ≤ rate p a := by
  apply le_min
  · exact mul_nonneg (by omega) (by omega)
  · linarith only [mul_nonneg (show 0 ≤ p-4*a by omega) (show 0 ≤ p+4*a by omega),
      mul_nonneg (show 0 ≤ p-4*a by omega) (show 0 ≤ p by omega),sq_nonneg p]

def curve (p a x : ℤ) := 45*p*(x*(8*(p-a)-x)-16*a^2)

lemma segment (p a u v l x r : ℤ) (hp : 0 ≤ p) (hl : l ≤ x) (hr : x ≤ r)
    (h1 : rate p a*(u*l+v) ≤ curve p a l) (h2 : rate p a*(u*r+v) ≤ curve p a r) :
    rate p a*(u*x+v) ≤ curve p a x := by
  rcases eq_or_lt_of_le hl with h|h
  · exact h ▸ h1
  apply le_of_mul_le_mul_left _ (show 0 < r-l by omega)
  have he := mul_nonneg (mul_nonneg hp (show 0 ≤ r-l by omega))
    (mul_nonneg (show 0 ≤ x-l by omega) (show 0 ≤ r-x by omega))
  unfold curve at *
  linarith only [he,mul_le_mul_of_nonneg_left h1 (show 0 ≤ r-x by omega),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ x-l by omega)]

lemma line_price {p a x : ℤ} (ha : 0 ≤ a) (hp : 4*a ≤ p) (hl : 4*a ≤ x)
    (hr : x ≤ 4*(p-a)) :
    rate p a*(3*x+2*min x (2*p)+4*min x p) ≤ curve p a x := by
  have h0 : 0 ≤ p := by omega
  have h1 : rate p a ≤ 36*p*(p-2*a) := min_le_left _ _
  have h2 : rate p a ≤ 5*(7*p^2-8*p*a-16*a^2) := min_le_right _ _
  have he : rate p a*(36*a) ≤ curve p a (4*a) := by
    unfold curve
    linarith only [mul_le_mul_of_nonneg_right h1 ha,
      mul_nonneg (mul_nonneg h0 ha) (show 0 ≤ p-2*a by omega)]
  have hf : rate p a*(9*p) ≤ curve p a p := by
    unfold curve
    linarith only [mul_le_mul_of_nonneg_right h2 h0]
  have hg : rate p a*(14*p) ≤ curve p a (2*p) := by
    unfold curve
    have hu := mul_nonneg ha (show 0 ≤ 2*p-5*a by omega)
    linarith only [mul_le_mul_of_nonneg_right h1 h0,mul_nonneg h0 hu,mul_nonneg h0 (sq_nonneg p)]
  have hh : rate p a*(20*p-12*a) ≤ curve p a (4*(p-a)) := by
    unfold curve
    linarith only [mul_le_mul_of_nonneg_right h1 h0,mul_nonneg (rate_ge ha hp) ha]
  rcases le_total x p with h|h
  · rw [min_eq_left (show x ≤ 2*p by omega),min_eq_left h,
      show 3*x+2*x+4*x=9*x+0 by ring]
    exact segment p a 9 0 (4*a) x p h0 hl h (by rw [show 9*(4*a)+0=36*a by ring];exact he)
      (by simpa only [add_zero] using hf)
  rcases le_total x (2*p) with h'|h'
  · rw [min_eq_left h',min_eq_right h,show 3*x+2*x+4*p=5*x+4*p by ring]
    exact segment p a 5 (4*p) p x (2*p) h0 h h'
      (by rw [show 5*p+4*p=9*p by ring];exact hf)
      (by rw [show 5*(2*p)+4*p=14*p by ring];exact hg)
  rw [min_eq_right h',min_eq_right h,show 3*x+2*(2*p)+4*p=3*x+8*p by ring]
  exact segment p a 3 (8*p) (2*p) x (4*(p-a)) h0 h' hr
    (by rw [show 3*(2*p)+8*p=14*p by ring];exact hg)
    (by rw [show 3*(4*(p-a))+8*p=20*p-12*a by ring];exact hh)

end Erdos176.Quartets
