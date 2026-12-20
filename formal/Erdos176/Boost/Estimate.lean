import Erdos176.Boost.Total
import Erdos176.Boost.Reindex

/-! A polynomial lower estimate for the contribution at each of the inner lengths.
The coefficient 183 in place of 184 absorbs the ceilings in B. -/
namespace Erdos176.Boost

def cutoff (q : ℕ) := (39*q^2+19)/20+6*q+2

def core (q d : ℤ) := 1521*q^3-2301*q^2*d-285*q*d^2+468*d^3-2340*q^2

def lowerMass (B q d : ℤ) :=
  30*B^3*q^2-30*B^3*q-30*B^2*d*q^3+15*B*d^2*q^4-30*B*q^2-3*d^3*q^5-30*d*q*B^3

lemma correction (B q d : ℤ) (hq : 40 ≤ q) (hb : q ≤ B) (hd : 0 ≤ d)
    (hdq : d ≤ q) (ht : 5*q*d ≤ 2*B) (hl : 39*q^2-12*d^2 ≤ 20*B)
    (hu : 20*B ≤ 39*q^2+60) :
    B^2*q*core q d ≤ 26*lowerMass B q d := by
  have hq' : 0 ≤ q := by omega
  have hb' : 0 ≤ B := by omega
  have h1 : 0 ≤ 20*B-39*q^2+12*d^2 := by omega
  have h2 : 0 ≤ (3*q^2-B)*B-q := by
    have h : 0 ≤ 3*q^2-B-1 := by nlinarith
    linarith only [mul_nonneg h hb',hb]
  have h3 : 0 ≤ 390*B*q^2-183*B^2-78*d*q^3 := by
    have h : 0 ≤ 1794*q^2-915*B := by nlinarith
    linarith only [mul_nonneg h hb',mul_le_mul_of_nonneg_right ht (sq_nonneg q)]
  unfold core lowerMass
  linarith only [mul_nonneg h1 (show 0 ≤ 39*B^2*q*(q-d) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hdq)),
    mul_nonneg (show 0 ≤ 780*B*q by positivity) h2,
    mul_nonneg (show 0 ≤ q^2*d^2 by positivity) h3]

lemma mass_core (B d q : ℕ) (hq : 40 ≤ q) (hb : q ≤ B) (hdq : d ≤ q)
    (ht : 5*q*d ≤ 2*B) (hl : 39*q^2 ≤ 20*B+12*d^2)
    (hu : 20*B ≤ 39*q^2+60) :
    (B:ℤ)^2*q*core q d ≤ 26*180*(2*mass B d q-(d:ℤ)*q*diagonal B) := by
  have he := correction B q d (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast ht) (by
      have hh : 39*(q:ℤ)^2 ≤ 20*(B:ℤ)+12*(d:ℤ)^2 := by exact_mod_cast hl
      linarith only [hh]) (by exact_mod_cast hu)
  have he' : d*q ≤ B := by rw [Nat.mul_comm];rw [Nat.mul_assoc] at ht; omega
  have hm := mass_lower B d q (by omega) hb he'
  have hg := congrArg (fun z : ℤ => (d:ℤ)*q*z) (diag_mass B)
  unfold lowerMass at he
  linarith only [he,hm,hg,show 0 ≤ (d:ℤ)*q*B by positivity]

lemma at_length (q d : ℕ) (hq : 40 ≤ q) (hd : 0 < d) (hd' : 3*d ≤ 2*q)
    (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) :
    (q:ℤ)^3*d*core q d ≤ 7020*sectionMass (cutoff q) q f d := by
  by_cases hc : 0 ≤ core q d
  case neg =>
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hc))
      (mul_nonneg (by decide) (section_nonneg _ _ _ _))
  let A := 3*q+(3*d^2+9)/10
  let B := cutoff q-2*A
  have hdq : d ≤ q := by omega
  have h0 := Nat.pow_le_pow_left hd' 2
  have h1 : 9*d^2 ≤ 4*q^2 := by nlinarith only [h0]
  have ha : 30*q+3*d^2 ≤ 10*A := by unfold A; omega
  have hn : B+2*A=cutoff q := by unfold B A cutoff; omega
  have hl : 39*q^2 ≤ 20*B+12*d^2 := by unfold B A cutoff; omega
  have hu : 20*B ≤ 39*q^2+60 := by unfold B A cutoff; omega
  have ht : 5*q^2 ≤ 3*B := by omega
  have hk : 5*q*d ≤ 2*B := by nlinarith only [Nat.mul_le_mul_left q hd',ht]
  have hb : q ≤ B := by nlinarith
  have hb0 : 0 < B := by omega
  have he := mass_core B d q hq hb hdq hk hl hu
  have hm := tri_moment B d q hb0 hd (fun u => f (A+u)) (fun _ => hf _)
  have hv := transfer (cutoff q) q d A B hd hdq ha hb0 hn ht hk f
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (B:ℤ)^2 by positivity)
  linarith only [hv,mul_le_mul_of_nonneg_left he
      (show 0 ≤ (q:ℤ)^2*((d:ℤ)+1) by positivity),
    mul_le_mul_of_nonneg_left hm (sq_nonneg (q:ℤ)),
    mul_nonneg (show 0 ≤ (B:ℤ)^2*(q:ℤ)^3 by positivity) hc]

end Erdos176.Boost
