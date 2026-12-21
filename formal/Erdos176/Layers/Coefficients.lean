import Erdos176.Layers.Path
import Erdos176.Bias.Weights
import Erdos176.Bias.Height
import Erdos176.Distinguished.Heavy
import Erdos176.Quartets.Total

/-! The integer coefficients for the strip comparison. -/
namespace Erdos176.Layers
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Coupling

/-- Count candidate rows in a column in one orientation, then double. -/
def slots (i r gap depth bound : ℕ) : ℕ :=
  2*∑ t ∈ range i, ((bound+r-1-gap*t)/r-depth)

def lost (k i j : ℕ) : ℤ :=
  max 0 ((i:ℤ)*height k j - slots i (i+j) (k-(i+j)) j ((k+1)*i+1))

def extra (k i j : ℕ) : ℤ :=
  max 0 ((i:ℤ)*height k i - slots i (i+j) (k-(i+j)) i ((k+1)*i-(i+j)))

def saving (k j i : ℕ) : ℤ :=
  if i < j then 2*lost k i j
  else if j < i then 2*extra k j i
  else lost k j j+extra k j j

def costW (k M : ℕ) (v : ℕ → ℤ) (j : ℕ) :=
  v j*((k:ℤ)*height k j*v j+4*∑ i ∈ range M, (min i j:ℕ)*(height k i:ℤ)*v i)

def costA (k M : ℕ) (v : ℕ → ℤ) (j : ℕ) :=
  2*v j*∑ i ∈ range M, saving k j i*height k i*v i

def start (g : Choice) (k : ℕ) := initialCost g k (intercept k)
def slope (g : Choice) (k : ℕ) := gradient g k (Coupling.rate k)

def coeffW (g : Choice) (k j : ℕ) :=
  let a := (k:ℤ)-3
  (-a)*g.scale k*(48*k*g.B*g.v j+12*costW k g.M g.v j) +
    if j=1 then 12*factor g k*((k:ℤ)-1)*((k:ℤ)-5)*a*k-(a-2)*slope g k*k else 0

def coeffS (g : Choice) (k j : ℕ) :=
  3*(k:ℤ)*(k-3)*(g.scale k*g.B*g.v j -
    if j=1 then factor g k*((k:ℤ)-1) else 0)

def coeffA (g : Choice) (k j : ℕ) :=
  12*((k:ℤ)-3)*g.scale k*costA k g.M g.v j

def row (g : Choice) (k : ℕ) (w : ℕ → ℤ) (j : ℕ) : Row :=
  ⟨k+1, j, coeffW g k j, coeffS g k j, coeffA g k j, w j, decide (k%4=3)⟩

def ceiling (g : Choice) (k : ℕ) :=
  (k:ℤ)*(k-3)*(start g k+8*((k:ℤ)+1)*(k-3)*slope g k +
    g.scale k*∑ j ∈ range g.M, g.charge k j)

def Row.distinctive (u : Row) :=
  least (fun t => u.score t) (2*u.j+2)+least (fun t => u.score t) (2*u.j+4)

def account (g : Choice) (k : ℕ) (w floors : ℕ → ℤ) :=
  ∑ j ∈ range g.M, ((row g k w j).distinctive+w j*floors j)

def Ready (g : Choice) (k : ℕ) (w : ℕ → ℤ) : Prop :=
  1 < g.M ∧ 8*g.M ≤ k+1 ∧ 2*g.L ≤ k ∧ 0 ≤ g.B ∧ 0 ≤ g.C ∧ 0 ≤ g.D ∧
  g.B*k ≤ 3*((k:ℤ)-1)*g.v 1 ∧ 0 ≤ slope g k ∧
  (∀ j ∈ range g.M, g.v j ≤ g.B ∧ 0 ≤ w j) ∧
  0 ≤ floorPath (chain (row g k w) 0 g.M) (k+1)

instance (g : Choice) (k : ℕ) (w : ℕ → ℤ) : Decidable (Ready g k w) := by
  unfold Ready
  infer_instance

def weightsV (k : ℕ) : List ℕ :=
  if k%4=3 then [380,348,312,276,239,186,154,117,87,47]
  else [365,333,295,258,222,182,159,136,115,94]

def kit (k : ℕ) := Bias.probes k 11 2900 (weightsV k)

def weightsD (k : ℕ) : List ℕ :=
  if k%4=3 then [28333,289702,160482,196740,79715,22332]
  else [3599,32480,23288,17275,14530,6889]

def multipliers (k j : ℕ) : ℤ :=
  ((k:ℤ)-3)*k*start (kit k) k*Bias.weight (weightsD k) j/(1000000*((k:ℤ)+1)^2)

def evenFloor (k j : ℕ) := Quartets.demand k j-12*((k:ℤ)+1)
def heavyFloor (k j : ℕ) := Distinguished.tiltedPrice k j/20-2*(height k j:ℤ)^2
def biasFloor (k j : ℕ) := Bias.price k j-2*(height k j:ℤ)^2

def margin (k : ℕ) (floors : ℕ → ℤ) :=
  account (kit k) k (multipliers k) floors-ceiling (kit k) k

end Erdos176.Layers
