import Erdos176.Smooth.Balance
import Erdos176.Smooth.Project

/-! A finite scalar condition sufficient for a contradiction. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

structure Choice where
  L : ℕ
  M : ℕ
  u : ℕ → ℤ
  v : ℕ → ℤ
  w : ℕ → ℤ
  cost : ℕ → ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  P : ℤ
  Q : ℤ
  T : ℤ
  mass_u : Residual.mass L u = P
  mass_b : Residual.mass L (tail L u) = Q
  sum_b : ∑ i ∈ range L, tail L u i = T

namespace Choice

def scale (g : Choice) (k : ℕ) :=
  6*g.C*g.D*g.A^2*((k:ℤ)-1)^2
def coeff (g : Choice) (j : ℕ) :=
  g.B*g.v j*(3*g.w j-88)-12*g.cost j
def charge (g : Choice) (k j : ℕ) :=
  g.B*g.v j*drop k j
def total (g : Choice) (k : ℕ) (W : ℤ) :=
  let p := (k:ℤ)+1
  let q := (k:ℤ)-1
  let E := p*q^2-W
  let R := ((k:ℤ)^2+4*k+8)*q^2+3*q*W
  let G := 2*p*E*g.Q+8*p^2*g.T^2
  let H := 4*g.A^2*q*(3*q+83)*W+9*q*((2*p*g.P-4*g.A^2)*E+16*p^2*g.A^2)
  g.B^2*k*(36*g.A*(g.C^2*R+g.D^2*G+8*g.C*g.D*g.A*p*q^2+8*g.C*g.D*g.A*q^3)
    +g.C*g.D*H)
def slope (g : Choice) (k : ℕ) :=
  g.total k 1-g.total k 0

lemma linear (g : Choice) (hk : 1 ≤ k) (f : ℕ → ℤ) :
    g.B^2*k*allowance k g.L g.u g.A g.C g.D (variance k 0 f) (energy k f) =
    g.total k 0 + g.slope k*variance k 0 f := by
  rw [show energy k f = ((k:ℤ)+1)*((k:ℤ)-1)^2-variance k 0 f by
    linarith only [variance_eq hk f]]
  unfold slope total allowance drift_cost flux_cost constant_part
  rw [g.mass_u,g.mass_b,g.sum_b]
  ring

def Pass (g : Choice) (k : ℕ) (den : ℤ) (b y : ℕ → ℤ) : Prop :=
  2*g.M ≤ k ∧ 2*g.L ≤ k ∧ 0 ≤ g.B ∧ 0 ≤ g.C ∧ 0 ≤ g.D ∧ 0 ≤ den ∧
  (∀ j ∈ range g.M, 0 ≤ y j ∧ y j ≤ g.scale k*g.coeff j) ∧
  g.slope k ≤ ∑ j ∈ range g.M, y j ∧
  den*g.total k 0 < floorPart k g.M (g.scale k) den g.coeff b (g.charge k) y

instance (g : Choice) (k : ℕ) (den : ℤ) (b y : ℕ → ℤ) : Decidable (g.Pass k den b y) := by
  unfold Pass
  infer_instance

theorem exclude (g : Choice) (safe : Safe (k^2) k f) (hk : 3 ≤ k)
    {den : ℤ} {b y : ℕ → ℤ} (ok : g.Pass k den b y)
    (hu : ∀ i, 0 ≤ g.u i) (ha : ∑ i ∈ range g.L, g.u i=g.A)
    (hv : ∀ i, 0 ≤ g.v i) (hz : g.v 0=0)
    (hw : ∀ j<g.M, 0<j → g.w j*variance k j f ≤ 8*bracket k (test k j f) (zsum k f))
    (ht : (∑ P ∈ field k, Mirror.both k g.M g.v f P ^2) ≤
      2*k*∑ j ∈ range g.M, g.cost j*variance k j f)
    (hb : ∀ j<g.M, b j ≤ den*variance k j f) : False := by
  obtain ⟨hm,hl,hB,hC,hD,hd,hy,hs,hc⟩ := ok
  have hh := projected safe hk hm hl hu ha hv hz hB hC hD hw _ ht
  rw [g.linear (by omega)] at hh
  exact balance safe.sign hm hd hb (fun _ hj => hy _ (mem_range.mpr hj)) hs hh hc

end Choice

#print axioms Choice.exclude

end Erdos176.Smooth
