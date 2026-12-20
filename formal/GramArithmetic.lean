import GramArithmetic.Base

/-!
Computational loops for the optional Lean replay. Keeping this small file
independent of mathlib lets Lake compile it to native code without compiling
the full library. The proofs of correctness are in Erdos176.Goss.Replay.
-/
namespace Erdos176.Goss.Pivots

@[specialize] def accumulate (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | t+1, acc => accumulate f t (acc + f t)

/-- The arithmetic expression is definitionally equal to the slot count. -/
def incidenceSum (k i j : Nat) : Int :=
  accumulate (fun t =>
    let d := t+1
    let r := (j-i)/d
    if d ∣ j-i then
      ((min (i/d+1) (k-r) - (k-1-(k^2-1-i)/d) : Nat) : Int)
    else 0) k 0

def upperAt (k : Nat) (u w : Int) (D : Nat → Int) (i j : Nat) : Int :=
  let t (r : Nat) : Int := if k+1 ∣ r then 1 else 0
  u * incidenceSum k i j + w * (t i * t j) - if i=j then D i else 0

def atSite (k : Nat) (u w : Int) (D : Nat → Int) (i j : Nat) : Int :=
  if i ≤ j then upperAt k u w D i j else upperAt k u w D j i

abbrev Rows := Array (Array Int)

def factors (T : Rows) : Nat → Nat → Int := fun i j =>
  if i ≤ j then (T[j]?.getD #[])[i]?.getD 0 else 0

/-- Keep the positive and negative sums as unbounded natural numbers.
The final subtraction is the only conversion to a signed integer. -/
def splitInner (x y : Array Int) : Nat → Nat → Nat → Int
  | 0, pos, neg => (pos : Int) - neg
  | t+1, pos, neg =>
    let a := x[t]?.getD 0
    let b := y[t]?.getD 0
    let m := a.natAbs * b.natAbs
    if a < 0 ↔ b < 0 then splitInner x y t (pos + m) neg
    else splitInner x y t pos (neg + m)

def inner (x y : Array Int) (n : Nat) : Int :=
  splitInner x y n 0 0

def diff (s : Int) (A : Block) (T : Rows) (i j : Nat) : Int :=
  s * A i j - inner (T[i]?.getD #[]) (T[j]?.getD #[]) i

def testRows (pivot : Int → Int) (floor : Int) (n : Nat) (s : Int) (A : Block) (T : Rows) : Bool :=
  decide (0 < s) && (List.range n).all fun j =>
    let a := diff s A T j j - floor
    decide (0 < a ∧ a < 2^62 ∧ factors T j j = pivot a) &&
      (List.range j).all fun i =>
        decide (A i j = A j i ∧ factors T i j = nearest (diff s A T i j) (factors T i i))

/-- The factor generator does not occur in the proof of test_sound. -/
def buildRows (pivot : Int → Int) (floor : Int) (n : Nat) (s : Int) (A : Block) : Rows := Id.run do
  let mut T : Rows := #[]
  for j in [0:n] do
    let mut col : Array Int := #[]
    for i in [0:j] do
      let previous := T[i]?.getD #[]
      let b := s * A i j - inner previous col i
      col := col.push (nearest b (previous[i]?.getD 0))
    let a := s * A j j - inner col col j - floor
    T := T.push (col.push (pivot a))
  return T

def chooseScale (n : Nat) (A : Block) : Int := Id.run do
  let mut biggest : Int := 1
  for i in [0:n] do
    biggest := max biggest (A i i)
  return (2^62-1) / biggest

end Erdos176.Goss.Pivots
