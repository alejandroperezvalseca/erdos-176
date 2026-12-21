import Erdos176.Quartets.Price

/-! Use the bound on the difference of the two error counts also at the upper end. -/
namespace Erdos176.Quartets
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma dominated {z x : ℤ} (h : |z| ≤ x) : z^2 ≤ x^2 := by
  have hh := mul_self_le_mul_self (abs_nonneg z) h
  rw [← sq,sq_abs,← sq] at hh
  exact hh

lemma price_pair (p a m z : ℤ) (ha : 0 ≤ a) (hp : 4*a ≤ p)
    (hm : 0 ≤ m) (hm' : m ≤ p) (hz : |z| ≤ a) (hz' : |z| ≤ m) (hz'' : |z| ≤ p-m) :
    rate p a*amountDue p m ≤ 360*p*(2*m*(2*(p-a)-m)-2*z^2) := by
  have h0 : 0 ≤ p := by omega
  have hx : rate p a ≤ 36*p*(p-2*a) := min_le_left _ _
  rcases le_total m a with h|h
  · have hh : amountDue p m ≤ 36*m := by unfold amountDue;omega
    have hu := mul_nonneg (mul_nonneg h0 hm) (show 0 ≤ a-m by omega)
    have hv := mul_nonneg (mul_nonneg h0 hm) (show 0 ≤ p-2*a by omega)
    linarith only [mul_le_mul_of_nonneg_right hx hm,hu,hv,
      mul_le_mul_of_nonneg_left hh (rate_ge ha hp),mul_le_mul_of_nonneg_left (dominated hz') h0]
  rcases le_total (p-a) m with ht|ht
  · have hh : amountDue p m ≤ 20*p := by unfold amountDue;omega
    have hu := mul_nonneg (mul_nonneg h0 (show 0 ≤ p-m by omega)) (show 0 ≤ m-(p-a) by omega)
    linarith only [mul_le_mul_of_nonneg_right hx h0,hu,
      mul_le_mul_of_nonneg_left hh (rate_ge ha hp),mul_le_mul_of_nonneg_left (dominated hz'') h0]
  have hl := line_price ha hp (x:=4*m) (by omega) (by omega)
  have he : 3*(4*m)+2*min (4*m) (2*p)+4*min (4*m) p = amountDue p m := by
    unfold amountDue;omega
  rw [he,curve] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (dominated hz) h0]

lemma paired_bill (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    rate ((k:ℤ)+1) (2*j+2)*amountDue ((k:ℤ)+1) (pairCount k h j f d) ≤
    360*((k:ℤ)+1)*jointMass k h j f d := by
  obtain ⟨hu,hz,hz',he⟩ := skew_bounds safe hk hp (by omega : 2*j < k) d
  rw [he]
  refine price_pair _ _ _ _ (by omega) (by omega) (pairCount_ge f h j d) hu hz hz' ?_
  have hx := (values safe hk hp (by omega : 2*j < k) d).1
  have hy := (values safe hk hp (by omega : 2*j < k) (d+h)).1
  rw [abs_le]
  unfold skewCount pairCount
  omega

def lower (k j : ℕ) := rate ((k:ℤ)+1) (2*j+2)*demand k j

lemma even_price (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=0) (hj : 4*(2*j+2) ≤ k+1) :
    lower k j ≤ 720*((k:ℤ)+1)*variance k j f := by
  have hx := total_due safe hk hp hh hj
  have he := sum_le_sum (s:=initial (model k h f)) fun d _ => paired_bill safe (by omega) hp hj d
  rw [← mul_sum,← mul_sum,joint_sum hp (model_binary k h f) (model_anti hp f)] at he
  have hr : 0 ≤ rate ((k:ℤ)+1) (2*j+2) := rate_ge (by omega) (by omega)
  unfold lower
  linarith only [mul_le_mul_of_nonneg_left hx hr,he]

end Erdos176.Quartets
