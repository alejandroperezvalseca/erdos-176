import Erdos176.Layers.Projection

/-! Use the first positive slot to remove the unknown endpoint correlation. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Coupling (factor rest change intercept)

def bonus (g : Choice) (k : ℕ) (f : ℕ → ℤ) :=
  3*factor g k*((k:ℤ)-1)*(4*((k:ℤ)-5)*variance k 1 f-reading k 1 f)

lemma endpoint (g : Choice) (safe : Safe (k^2) k f) (hk : 3≤k) (ho : k%2=1)
    (hc : 0 ≤ g.C) (hd : 0 ≤ g.D) :
    factor g k*change k f 0 0+bonus g k f ≤
      factor g k*rest k f 0 0+3*factor g k*((k:ℤ)-1)*reserve k 1 f := by
  have hh : 0 ≤ factor g k := by unfold factor;positivity
  have hq : (0:ℤ) ≤ k-1 := by omega
  have he := mul_le_mul_of_nonneg_left (Coupling.initial safe hk ho)
    (by positivity : 0 ≤ factor g k*((k:ℤ)-1))
  unfold change bonus rest reserve
  linarith only [he]

lemma apply_credit (g : Choice) (safe : Safe (k^2) k f) (hk : 3 ≤ k)
    (hm : 1<g.M) (hM : 2*g.M ≤ k)
    (hb : 0 ≤ g.B) (hc : 0 ≤ g.C) (hd : 0 ≤ g.D) (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0)
    (ha : g.B*k ≤ 3*((k:ℤ)-1)*g.v 1) :
    3*factor g k*((k:ℤ)-1)*reserve k 1 f ≤
      g.scale k*g.B*(∑ j ∈ range g.M, g.v j*credit k g.M j f) := by
  have he := single_le_sum (f:=fun i => g.v i*credit k g.M i f) (s:=range g.M)
    (fun i hi => by
      by_cases h : i=0
      · simp [h,hz]
      exact mul_nonneg (hv i) (credit_nonneg safe (by omega) hM (mem_range.mp hi) (by omega)))
    (mem_range.mpr hm)
  have hq : (0:ℤ) ≤ k-1 := by omega
  obtain ⟨hs,hu⟩ := first_credit safe hk hm
  have h1 := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 6*g.C*g.D*g.A^2*((k:ℤ)-1)^2*g.B)
  have h2 := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ 3*g.B*g.C*g.D*g.A^2*((k:ℤ)-1)*reserve k 1 f)
  have h3 := mul_le_mul_of_nonneg_left hu
    (by have := hv 1; positivity : 0 ≤ 3*g.B*g.C*g.D*g.A^2*((k:ℤ)-1)^2*g.v 1)
  unfold Choice.scale factor
  linarith only [h1,h2,h3]

def frame (g : Choice) (k : ℕ) (f : ℕ → ℤ) :=
  g.scale k*(∑ j ∈ range g.M, part k g.M g.B g.v f j)+(k:ℤ)*bonus g k f

theorem affine_with_ends (g : Choice) (safe : Safe (k^2) k f) (hk : 11≤k) (ho : k%2=1)
    (hm : 1<g.M) (hM : 2*g.M ≤ k) (hl : 2*g.L≤k)
    (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0) (hb : 0 ≤ g.B)
    (hc : 0 ≤ g.C) (hd : 0 ≤ g.D)
    (ht : (∑ P ∈ field k, Mirror.both k g.M g.v f P ^2) ≤
      2*∑ j ∈ range g.M, capacity k g.M g.B g.v f j)
    (hi : g.B*k ≤ 3*((k:ℤ)-1)*g.v 1) (H : ℤ)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H) :
    frame g k f+9*k*factor g k*H ≤ (k:ℤ)*(start g k+slope g k*variance k 0 f) := by
  have hk' : 3≤k := by omega
  have hr := Coupling.norm_bound (H:=H) (J:=0) safe hk' hl hu ha hc hd hh
    (by simpa only [sub_zero] using beyond_sq safe.sign (by omega))
  have he := projected safe hk' hM hu ha hv hz hb hc hd hr ht
  change g.scale k*((∑ j ∈ range g.M, part k g.M g.B g.v f j)+
      k*g.B*∑ j ∈ range g.M, g.v j*credit k g.M j f) ≤
      g.B^2*(k:ℤ)^2*(allowance k g.L g.u g.A g.C g.D (variance k 0 f) (Smooth.energy k f)
        -g.C*g.D*g.A^2*rest k f H 0) at he
  have hp := mul_le_mul_of_nonneg_left (apply_credit g safe hk' hm hM hb hc hd hv hz hi)
    (Nat.cast_nonneg (α:=ℤ) k)
  have hl' := congrArg (fun z : ℤ => (k:ℤ)*z) (g.linear (k:=k) (by omega) f)
  have he' : g.scale k*(∑ j ∈ range g.M, part k g.M g.B g.v f j) +
      k*(3*factor g k*((k:ℤ)-1)*reserve k 1 f) ≤
      (k:ℤ)*(g.total k 0+g.slope k*variance k 0 f-factor g k*rest k f H 0) := by
    dsimp only at hl'
    unfold factor at hp ⊢
    linarith only [he,hp,hl']
  have hc' := mul_le_mul_of_nonneg_left (endpoint g safe hk' ho hc hd)
    (Nat.cast_nonneg (α:=ℤ) k)
  have hq := mul_le_mul_of_nonneg_left (Coupling.change_lower safe hk 0 0)
    (show 0 ≤ (k:ℤ)*factor g k by unfold factor;positivity)
  rw [show rest k f H 0=rest k f 0 0+9*H by unfold rest;ring] at he'
  unfold frame start slope Coupling.initialCost Coupling.gradient
  linarith only [he',hc',hq]

theorem affine (g : Choice) (safe : Safe (k^2) k f) (hk : 11≤k) (ho : k%2=1)
    (hm : 1<g.M) (hM : 2*g.M ≤ k) (hl : 2*g.L≤k)
    (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0) (hb : 0 ≤ g.B)
    (hc : 0 ≤ g.C) (hd : 0 ≤ g.D)
    (ht : (∑ P ∈ field k, Mirror.both k g.M g.v f P ^2) ≤
      2*∑ j ∈ range g.M, capacity k g.M g.B g.v f j)
    (hi : g.B*k ≤ 3*((k:ℤ)-1)*g.v 1) :
    frame g k f ≤ (k:ℤ)*(start g k+slope g k*variance k 0 f) := by
  simpa only [mul_zero,add_zero] using affine_with_ends g safe hk ho hm hM hl hu ha hv hz
    hb hc hd ht hi 0 (by simpa only [sub_zero] using ends_square safe (by omega))

#print axioms affine

end Erdos176.Layers
