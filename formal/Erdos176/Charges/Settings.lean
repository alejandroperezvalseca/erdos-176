import Erdos176.Charges.Project
import Erdos176.Charges.Light
import Erdos176.Charges.Cubic

/-! One finite average and one vector of strip coefficients for all comparisons. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

set_option maxRecDepth 8192

def stencil : List ℕ :=
  [1053,942,844,755,676,606,543,486,436,390,350,314,282,253,227,204,
   184,166,150,136,123,112,102,94,87,81,75,71,68,65,63,63]
def vector : List ℕ := [382,347,305,262,190,165,141,118,95,71]
def u (i : ℕ) : ℤ := stencil[i]?.getD 0

def setting : Choice where
  L := 32
  M := 11
  u := u
  v := Bias.weight vector
  w := 0
  cost := 0
  A := 10001
  B := 1000
  C := 20855
  D := 1
  P := 5624665
  Q := 397439568
  T := 80032
  mass_u := by decide
  mass_b := by decide
  sum_b := by decide

lemma total_u : ∑ i ∈ range 32, u i=10001 := by decide

def select (k : ℕ) (entries : List ℕ) (scale : ℕ → ℤ) (j : ℕ) : ℤ :=
  ((k:ℤ)-3)*k*offset setting k*Bias.weight entries j/
    (1000000*((k:ℤ)+1)^2*scale j)

def byDivisor (k r : ℕ) : ℕ → ℤ :=
  let v := if r=3 then [0,2107000,3149000,238000] else
    if r=5 then [387000,3534000,2769000,2996000] else
    [727000,4146000,3952000,3684000,1491000]
  select k v (fun _ => (k:ℤ)+1)

def firstWeights (k : ℕ) :=
  select k [1237663,4416122,3644461,2872753,2153796,1750376,1289438] (fun _ => 1)

def secondWeights (k : ℕ) :=
  select k [180708,1056648,705478,477324,93213] (weight k)

theorem impossible (safe : Safe (k^2) k f) (hk : 11 ≤ k) (hp : k+1=2*h)
    (c : Price) (w : ℕ → ℤ) (ok : Pass setting k c w) (hf : c.Covers k h 11 f) : False := by
  refine exclude safe hk hp ok (fun _ => Nat.cast_nonneg _) total_u ?_ rfl hf
  intro i
  change 0 ≤ Bias.weight vector i
  unfold Bias.weight
  split <;> simp

#print axioms impossible

end Erdos176.Charges
