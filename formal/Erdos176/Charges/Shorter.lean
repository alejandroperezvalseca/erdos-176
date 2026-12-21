import Erdos176.Charges.Settings
import Erdos176.Stability.Bound

/-! A shorter effective averaging length for periods 96 and 102. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def stencil' : List ℕ :=
  [1680,1399,1164,969,807,672,559,466,388,323,269,224,186,155,129,107,
   89,74,62,52,43,36,30,25,20,17,14,12,10,8,6,5]
def vector' : List ℕ := [338,272,227,184,145,106,64,14,0,0]
def u' (i : ℕ) : ℤ := stencil'[i]?.getD 0

def brief : Choice where
  L := 32
  M := 11
  u := u'
  v := Bias.weight vector'
  w := 0
  cost := 0
  A := 10000
  B := 1000
  C := 12636
  D := 1
  P := 9195918
  Q := 224177904
  T := 48738
  mass_u := by decide
  mass_b := by decide
  sum_b := by decide

lemma total_u' : ∑ i ∈ range 32, u' i=10000 := by decide

def shortWeights (k j : ℕ) : ℤ :=
  ((k:ℤ)-3)*k*offset brief k*Bias.weight [166449,1608236,2659963,570340] j/
    (1000000*((k:ℤ)+1)^2*((k:ℤ)+1))

lemma brief_impossible (safe : Safe (k^2) k f) (hk : 64 ≤ k) (hp : k+1=2*h)
    (hd : 3 ∣ k+1) (ok : Pass brief k (divisor k 3) (shortWeights k)) : False := by
  refine exclude safe (by omega) hp ok (fun _ => Nat.cast_nonneg _) total_u' ?_ rfl
    (divisor_covers (M:=11) safe (by omega) hp (by decide) (by decide) hd (by omega))
  intro j
  change 0 ≤ Bias.weight vector' j
  unfold Bias.weight
  split <;> simp

theorem div95 : ForcesTwo (95^2) 95 :=
  Stability.from_impossible fun _ h =>
    brief_impossible h (by decide) (h:=48) (by decide) (by decide) (by decide +kernel)

theorem div101 : ForcesTwo (101^2) 101 :=
  Stability.from_impossible fun _ h =>
    brief_impossible h (by decide) (h:=51) (by decide) (by decide) (by decide +kernel)

#print axioms div95
#print axioms div101

end Erdos176.Charges
