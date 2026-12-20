import Erdos176.Moment
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max

/-! The mixed derivative of the quartic weight, summed over consecutive active slots.
All identities use rational arithmetic. The sum is evaluated by deleting its last slot. -/

namespace Erdos176.Quartic
open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def mixed (n q r i a b : ℚ) : ℚ :=
  (q^2 - i*(i+r) - (q-i)*(q-i-r)) * (n^2+(n-2*a)*(n-2*b)) -
  2*i*(i+r)*b*(n-b) - 2*(q-i)*(q-i-r)*a*(n-a)

def edge (m r p a b d : ℚ) := p^2*(d-a)*(2*b+(2*p+3*m+2*r)*d)

def cAB (l m p r : ℚ) :=
  10*(4*l*p + (l+p)*(m+r) + m*(r-1) + 2*r^2)

def cAD (l m p r : ℚ) :=
  5*(4*l^2*p + l^2*(m+2*(r-1)) + 2*l*p^2 + 2*l*p*(5*m+3*r) +
    l*(2*m^2+(6*(r-1)+3)*m+4*r^2) + p*(2*m^2+2*m*r+m+2*r^2) +
    (2*m+r)*(m*(r-1)+2*r^2))

def cDD (l m p r : ℚ) :=
  20*l*p*(l^2+p^2) + 5*(l^3+p^3)*(m+2*(r-1)) + 40*l^2*p^2 +
  5*l*p*(l+p)*(17*m+14*r) +
  10*(l^2+p^2)*(2*m^2+(5*(r-1)+3)*m+(3*(r-1)+2)*r) +
  10*l*p*(10*m^2+(17*(r-1)+15)*m+8*r^2) +
  5*(l+p)*(4*m^3+(14*(r-1)+10)*m^2+(17*(r-1)+14)*m*r+6*r^3) +
  2*(m^4+(10*(r-1)+4)*m^3+((25*(r-1)+15)*r+1)*m^2+
      ((20*(r-1)+15)*r^2-1)*m+5*r^4)

def credit (l m p r a b d : ℚ) :=
  cAB l m p r*a*b + cAD l m p r*a*d + cAD p m l r*b*d + cDD l m p r*d^2

def primitive (l m p r a b d : ℚ) :=
  (m+1)*(credit l m p r a b d + 5*(edge m r p a b d + edge m r l b a d))

lemma credit_nonneg {l m p r a b d : ℚ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ credit l m p r a b d := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : 0 ≤ r-1 := by linarith
  have h2 : 0 ≤ (20*(r-1)+15)*r^2-1 := by
    have hh : 1 ≤ r^2 := by nlinarith
    linarith only [mul_nonneg h1 (sq_nonneg r),hh]
  unfold credit cAB cAD cDD
  positivity

lemma primitive_zero (l p r a b d : ℚ) :
    primitive l 0 p r a b d = 5 * mixed (a+b+(l+p+r)*d) (l+p+r) r l a b := by
  unfold primitive credit cAB cAD cDD edge mixed
  ring

lemma primitive_step (l m p r a b d : ℚ) :
    primitive l (m+1) p r a b d =
    primitive l m (p+1) r (a+d) b d +
    5 * mixed (a+b+(l+(m+1)+p+r+(m+1))*d) (l+(m+1)+p+r) r
      (l+(m+1)) a (b+(m+1)*d) := by
  unfold primitive credit cAB cAD cDD edge mixed
  ring

end Erdos176.Quartic
