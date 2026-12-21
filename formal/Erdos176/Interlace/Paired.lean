import Erdos176.Interlace.Charges

/-! The exact variance of two columns pays for their truncated total count. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def jointMass (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  mass k j f d + mass k j f (d+h)

def skewCount (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  errors k h j f d - errors k h j f (d+h)

def units (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  min (2*pairCount k h j f d) ((k:ℤ)+1)

def gamma (p a : ℤ) := 3*p^2-4*a*p-4*a^2

lemma gamma_nonneg {p a : ℤ} (ha : 0 ≤ a) (hp : 4*a ≤ p) : 0 ≤ gamma p a := by
  unfold gamma
  linarith only [sq_nonneg p,sq_nonneg a,mul_nonneg (show 0 ≤ p-4*a by omega)
    (show 0 ≤ p+4*a by omega),mul_nonneg (show 0 ≤ p-4*a by omega) (show 0 ≤ p by omega)]

lemma skew_bounds (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hj : 2*j < k)
    (d : ZMod (k+1)) :
    pairCount k h j f d ≤ (k:ℤ)+1 ∧
    |skewCount k h j f d| ≤ 2*(j:ℤ)+2 ∧ |skewCount k h j f d| ≤ pairCount k h j f d ∧
    jointMass k h j f d = 2*pairCount k h j f d*(2*((k:ℤ)+1-(2*j+2))-pairCount k h j f d)
      -2*skewCount k h j f d^2 := by
  have hx := values safe hk hp hj d
  have hy := values safe hk hp hj (d+h)
  have he := neighbors safe hk hp hj d
  have hh := neighbors safe hk hp hj (d+h)
  rw [add_assoc,double_h h hp,add_zero] at hh
  have h1 : 0 ≤ errors k h j f d := misses_nonneg ..
  have h2 : 0 ≤ errors k h j f (d+h) := misses_nonneg ..
  unfold pairCount skewCount jointMass
  rw [abs_le,abs_le,hx.2,hy.2]
  exact ⟨by omega,by omega,by omega,by ring⟩

lemma scalar_price (p a m z : ℤ) (ha : 0 ≤ a) (hp : 4*a ≤ p)
    (hm : 0 ≤ m) (hm' : m ≤ p) (hz : |z| ≤ a) (hz' : |z| ≤ m) :
    gamma p a*min (2*m) p ≤ 2*p*(2*m*(2*(p-a)-m)-2*z^2) := by
  have hu : 0 ≤ a^2-z^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg z) hz
    rw [← sq,sq_abs] at hh
    nlinarith only [hh]
  have h0 : 0 ≤ p := by omega
  unfold gamma
  rcases le_total p (2*m) with hb|hb
  · rw [min_eq_right hb]
    have hx := mul_nonneg (show 0 ≤ 2*m-p by omega) (show 0 ≤ 3*p-4*a-2*m by omega)
    linarith only [mul_nonneg h0 hx,mul_nonneg h0 hu]
  rw [min_eq_left hb]
  rcases le_total m a with hc|hc
  · have hh := mul_self_le_mul_self (abs_nonneg z) hz'
    rw [← sq,sq_abs] at hh
    have hx := mul_nonneg (mul_nonneg h0 hm) (show 0 ≤ p-4*m by omega)
    linarith only [hx,mul_le_mul_of_nonneg_left hh h0,mul_nonneg (sq_nonneg a) hm]
  have hx : 0 ≤ p*m-2*a^2 := by
    linarith only [mul_nonneg (show 0 ≤ p-2*a by omega) ha,
      mul_nonneg h0 (show 0 ≤ m-a by omega)]
  linarith only [mul_nonneg (show 0 ≤ p-2*m by omega) hx,mul_nonneg h0 hu]

lemma price_one (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    gamma ((k:ℤ)+1) (2*j+2) * units k h j f d ≤ 2*((k:ℤ)+1)*jointMass k h j f d := by
  obtain ⟨hu,hz,hz',he⟩ := skew_bounds safe hk hp (by omega : 2*j < k) d
  rw [he]
  exact scalar_price _ _ _ _ (by omega) (by omega) (pairCount_ge f h j d) hu hz hz'

lemma joint_sum (hp : k+1=2*h) (hw : binary w) (ha : anti w h) (f : ℕ → ℤ) (j : ℕ) :
    ∑ d ∈ initial w, jointMass k h j f d = variance k j f := by
  rw [← mass_total,← half_split hp (initial_sep hp hw ha) (count_initial hp hw ha),← sum_add_distrib]
  rfl

end Erdos176.Interlace
