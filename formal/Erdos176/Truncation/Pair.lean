import Erdos176.Interlace.Paired
import Erdos176.Truncation.Change

/-! Convert both truncations into a column variance with one common price. -/
namespace Erdos176.Truncation
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def rate (p a : ℤ) := 5*p^2-6*p*a-9*a^2
def due (p m : ℤ) := 6*min (2*m) p+min (6*m) (2*p)

lemma rate_ge {p a : ℤ} (ha : 0 ≤ a) (hp : 4*a ≤ p) : 0 ≤ rate p a := by
  unfold rate
  linarith only [mul_nonneg ha (sub_nonneg.mpr hp),
    mul_nonneg (by omega : 0≤p) (sub_nonneg.mpr hp),sq_nonneg a]

lemma scalar (p a m z : ℤ) (ha : 0 ≤ a) (hp : 4*a ≤ p)
    (hm : 0 ≤ m) (hm' : m ≤ p) (hz : |z| ≤ a) (hz' : |z| ≤ m) :
    rate p a*due p m ≤ 27*p*(2*m*(2*(p-a)-m)-2*z^2) := by
  have hn : 0 ≤ p := by omega
  have hu : 0 ≤ a^2-z^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg z) hz
    rw [← sq,sq_abs] at hh
    nlinarith only [hh]
  unfold rate due
  by_cases hb : 2*m ≥ p
  · rw [min_eq_right hb,min_eq_right (by omega : 2*p ≤ 6*m)]
    have hx := mul_nonneg (show 0 ≤ 2*m-p by omega) (show 0 ≤ 3*p-4*a-2*m by omega)
    linarith only [mul_nonneg hn hx,mul_nonneg hn hu,mul_nonneg hn (sq_nonneg (p-6*a))]
  rw [min_eq_left (by omega : 2*m ≤ p)]
  by_cases hc : 3*m ≥ p
  · rw [min_eq_right (by omega : 2*p ≤ 6*m)]
    have hs : 0 ≤ 3*m-p := by omega
    have ht := mul_nonneg hn (show 0 ≤ p-2*m by omega)
    linarith only [mul_nonneg hs (sq_nonneg (p-6*a)),mul_nonneg hs ht,mul_nonneg hn hu]
  rw [min_eq_left (by omega : 6*m ≤ 2*p)]
  rcases le_total m a with hd|hd
  · have hh := mul_self_le_mul_self (abs_nonneg z) hz'
    rw [← sq,sq_abs] at hh
    have ht := mul_nonneg (mul_nonneg hn hm) (sub_nonneg.mpr hd)
    linarith only [ht,mul_le_mul_of_nonneg_left hh hn,mul_nonneg hm (sq_nonneg (p-3*a))]
  have hx : 0 ≤ p*m-3*a^2 := by
    linarith only [mul_nonneg (show 0 ≤ p-3*a by omega) ha,
      mul_nonneg hn (show 0 ≤ m-a by omega)]
  linarith only [mul_nonneg (show 0 ≤ p-3*m by omega) hx,mul_nonneg hn hu]

def fee (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  due ((k:ℤ)+1) (pairCount k h j f d)

lemma fee_le (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    rate ((k:ℤ)+1) (2*j+2) * fee k h j f d ≤
    27*((k:ℤ)+1)*jointMass k h j f d := by
  obtain ⟨hu,hz,hz',he⟩ := skew_bounds safe hk hp (by omega : 2*j < k) d
  rw [he]
  exact scalar _ _ _ _ (by omega) (by omega) (pairCount_ge f h j d) hu hz hz'

end Erdos176.Truncation
