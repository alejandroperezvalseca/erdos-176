import Erdos176.Coupling.Cancel

/-! Compare the reweighted tests with an affine bound on the full variance. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def initialCost (g : Choice) (k : ℕ) (u : ℤ) := g.total k 0-factor g k*u
def gradient (g : Choice) (k : ℕ) (z : ℤ) := g.slope k-factor g k*z

variable {H J u z : ℤ}

lemma coupled (g : Choice) (safe : Safe (k^2) k f) (hk : 3≤k) (ho : k%2=1)
    (hm : 1<g.M) (hM : 2*g.M ≤ k) (hl : 2*g.L≤k)
    (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0) (hb : 0 ≤ g.B)
    (hc : 0 ≤ g.C) (hd : 0 ≤ g.D)
    (hw : ∀ j<g.M, 0<j → g.w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f))
    (ht : (∑ P ∈ field k, Mirror.both k g.M g.v f P ^2) ≤
      2*k*∑ j ∈ range g.M, g.cost j*variance k j f)
    (hi : g.B*k ≤ 6*((k:ℤ)-1)*g.v 1)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H)
    (hj : bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f-J)
    (hr : u+z*variance k 0 f ≤ change k f H J) :
    (∑ j ∈ range g.M, (coeff g k j*variance k j f-penalty g k j)) ≤
      initialCost g k u + gradient g k z*variance k 0 f := by
  have he := projected safe hk hM hu ha hv hz hb hc hd
    (norm_bound safe hk hl hu ha hc hd hh hj) g.cost ht (w:=g.w)
  change g.scale k*retained g k f ≤
      g.B^2*k*(allowance k g.L g.u g.A g.C g.D (variance k 0 f) (Smooth.energy k f)
        -g.C*g.D*g.A^2*rest k f H J) at he
  rw [mul_sub,g.linear (by omega)] at he
  have he' : g.scale k*retained g k f ≤ g.total k 0+g.slope k*variance k 0 f-
      factor g k*rest k f H J := by
    unfold factor
    linarith only [he]
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ factor g k by unfold factor;positivity)
  have hc' := cancel g safe hk ho hc hd H J
  have hi' := retain g hm hb hc hd hv hz hw hi hk
  unfold initialCost gradient
  linarith only [he',hr',hc',hi']

#print axioms coupled

end Erdos176.Coupling
