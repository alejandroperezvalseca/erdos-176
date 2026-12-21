import Erdos176.Interlace.Tilt

/-! Keep separate error terms for the first two observations of a tilted word. -/
namespace Erdos176.Distinguished
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma lower_cubic (p g D : ℤ) (hp : 164 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p)
    (hd : 4 ≤ D) (he : D ≤ 22) :
    (3*p^2+(4*D+10)*p)*(4*g-p) ≤
      10*(g^3-g^2*p+g*p^2-4*g)+20*p*D*(2*g-p) := by
  have hn : 0 ≤ p := by omega
  have h0 : 160*g ≤ p^2 := by
    linarith only [mul_nonneg hn (show 0 ≤ p-160 by omega),hu]
  by_cases h : 2*p ≤ 3*g
  · have h1 := mul_nonneg (show 0 ≤ 10*g+5*p by omega) (sq_nonneg (4*g-3*p))
    have h2 := mul_nonneg (show 0 ≤ 3*p-2*g by omega)
      (mul_nonneg hn (show 0 ≤ p-164 by omega))
    have h3 := mul_nonneg hn (show 0 ≤ 3*g-2*p by omega)
    have h4 := mul_nonneg h3 (show 0 ≤ D-4 by omega)
    linarith only [h0,h1,h2,h3,h4,sq_nonneg p]
  have h1 := mul_nonneg (show 0 ≤ 10*g+2*p by omega) (sq_nonneg (5*g-3*p))
  have h2 := mul_nonneg (show 0 ≤ 57*p-80*g by omega)
    (mul_nonneg hn (show 0 ≤ p-164 by omega))
  have h3 := mul_nonneg hn (show 0 ≤ 2*p-3*g by omega)
  have h4 := mul_nonneg h3 (show 0 ≤ 22-D by omega)
  linarith only [h0,h1,h2,h3,h4,sq_nonneg p]

def refined (p b c : ℤ) := 3*p^2-20*b*p+(4*(2*b-c)+10)*p

lemma two_costs (p g e T a r W b c : ℤ) (hp : 164 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p)
    (hd : 4 ≤ 2*b-c) (hd' : 2*b-c ≤ 22)
    (hr : 0 ≤ r) (ht : p^2-4 ≤ 2*T) (he : 4*e=2*T-g^2)
    (hi : r*(e+(2*g-p)*a) ≤ W+b*p*r)
    (hy : r*T ≤ r*(e+p*a)+2*W+c*p*r) :
    r*refined p b c ≤ 20*W := by
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ p by omega)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*g-p by omega)
  have h3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hr (show 0 ≤ g by omega))
  have h4 := congrArg (fun z => r*(p-g)*z) he
  have h5 := mul_le_mul_of_nonneg_left (lower_cubic p g _ hp hl hu hd hd') hr
  apply le_of_mul_le_mul_left _ (show 0 < 4*g-p by omega)
  unfold refined
  linarith only [h1,h2,h3,h4,h5]

#print axioms two_costs

end Erdos176.Distinguished
