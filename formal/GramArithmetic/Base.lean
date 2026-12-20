/-!
Shared definitions for integer elimination. This file only depends on the
Lean prelude. The arithmetic and reflection proofs import the same formulas
as the executable checker.
-/
namespace Erdos176.Goss.Pivots

abbrev Block := Nat → Nat → Int

/-- Signed division with the same tie rule as the C++ implementation. -/
def nearest (x d : Int) : Int :=
  x.tdiv d + (if 2 * x.tmod d > d then 1 else 0)
    - (if 2 * x.tmod d < -d then 1 else 0)

def flip (z i : Nat) := 2*z-i

def plus (z : Nat) (G : Block) : Block := fun i j =>
  if i = z ∨ j = z then 2 * G i j else G i j + G i (flip z j)

def minus (z : Nat) (G : Block) : Block := fun i j => G i j - G i (flip z j)

end Erdos176.Goss.Pivots
