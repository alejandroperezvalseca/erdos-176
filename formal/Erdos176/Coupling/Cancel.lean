import Erdos176.Coupling.Project

/-! Eliminate the initial reading with part of the correlation at the first positive slot. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def base (g : Choice) (j : ℕ) :=
  g.B*g.v j*(3*g.w j-80)-12*g.cost j

def factor (g : Choice) (k : ℕ) := g.B^2*k*g.C*g.D*g.A^2

def bonus (g : Choice) (k : ℕ) :=
  3*factor g k*((k:ℤ)-1)*(4*((k:ℤ)-5)-g.w 1)

def coeff (g : Choice) (k j : ℕ) :=
  g.scale k*base g j + if j=1 then bonus g k else 0

def penalty (g : Choice) (k j : ℕ) := g.scale k*g.charge k j

def change (k : ℕ) (f : ℕ → ℤ) (H J : ℤ) :=
  ((k:ℤ)-1)*((2*((k:ℤ)-1)+90)*variance k 0 f-
    48*((k:ℤ)+1)*(k-1)-96*budget k f)+9*H+J

def rest (k : ℕ) (f : ℕ → ℤ) (H J : ℤ) :=
  ((k:ℤ)-1)*((14*((k:ℤ)-1)+90)*variance k 0 f-
    12*bracket k (zsum k f) (ends k f))+9*H+J

def retained (g : Choice) (k : ℕ) (f : ℕ → ℤ) :=
  ∑ j ∈ range g.M, (base g j*variance k j f-g.charge k j+3*g.B*(g.v j*slack k j g.w f))

lemma decompose (g : Choice) (f : ℕ → ℤ) (k : ℕ) (hm : 1 < g.M) :
    (∑ j ∈ range g.M, (coeff g k j*variance k j f-penalty g k j)) =
      g.scale k*(∑ j ∈ range g.M, (base g j*variance k j f-g.charge k j))+
      bonus g k*variance k 1 f := by
  have he (j : ℕ) :
      coeff g k j*variance k j f-penalty g k j =
        g.scale k*(base g j*variance k j f-g.charge k j) +
        if j=1 then bonus g k*variance k 1 f else 0 := by
    unfold coeff penalty
    split_ifs with h
    · subst j;ring
    · ring
  simp only [he,sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr hm)]

lemma retain (g : Choice) (hm : 1<g.M) (hb : 0 ≤ g.B) (hc : 0 ≤ g.C) (hd : 0 ≤ g.D)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0)
    (hw : ∀ j<g.M, 0<j → g.w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f))
    (ha : g.B*k ≤ 6*((k:ℤ)-1)*g.v 1) (hk : 3≤k) :
    (∑ j ∈ range g.M, (coeff g k j*variance k j f-penalty g k j))+
      3*factor g k*((k:ℤ)-1)*slack k 1 g.w f ≤
      g.scale k*retained g k f+bonus g k*variance k 1 f := by
  have he := single_le_sum (f:=fun i => g.v i*slack k i g.w f) (s:=range g.M)
    (fun i hi => by
      by_cases h : i=0
      · simp [h,hz]
      exact mul_nonneg (hv i) (sub_nonneg.mpr (hw i (mem_range.mp hi) (by omega))))
    (mem_range.mpr hm)
  have hq : (0:ℤ) ≤ k-1 := by omega
  have hs : 0 ≤ slack k 1 g.w f := sub_nonneg.mpr (hw _ hm (by decide))
  have h1 := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 18*g.C*g.D*g.A^2*((k:ℤ)-1)^2*g.B)
  have h2 := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ 3*g.B*g.C*g.D*g.A^2*((k:ℤ)-1)*slack k 1 g.w f)
  rw [decompose g f k hm,retained,sum_add_distrib,← mul_sum,Choice.scale,factor]
  linarith only [h1,h2]

lemma cancel (g : Choice) (safe : Safe (k^2) k f) (hk : 3 ≤ k) (ho : k%2=1)
    (hc : 0 ≤ g.C) (hd : 0 ≤ g.D) (H J : ℤ) :
    factor g k*change k f H J+bonus g k*variance k 1 f ≤
      factor g k*rest k f H J+3*factor g k*((k:ℤ)-1)*slack k 1 g.w f := by
  have hh : 0 ≤ factor g k := by unfold factor;positivity
  have hq : (0:ℤ) ≤ k-1 := by omega
  have he := mul_le_mul_of_nonneg_left (initial safe hk ho)
    (by positivity : 0 ≤ factor g k*((k:ℤ)-1))
  unfold change bonus rest slack
  linarith only [he]

end Erdos176.Coupling
