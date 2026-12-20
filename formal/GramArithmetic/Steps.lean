import GramArithmetic.Packed

/-! For every possible distance between two sites, compute its short list
of admissible steps once. Reuse these lists in both reflection blocks. -/
namespace Erdos176.Goss.Pivots.Packed

def divisors (r : Nat) : Nat → List Nat
  | 0 => []
  | t+1 =>
    let earlier := divisors r t
    if t+1 ∣ r then (t+1)::earlier else earlier

def steps (k : Nat) : Array (List Nat) :=
  Array.ofFn (fun i : Fin (k^2) => divisors i.val k)

def counts (k i j : Nat) : List Nat → Int
  | [] => 0
  | d::ds =>
    let r := (j-i)/d
    let size : Nat := min (i/d+1) (k-r) - (k-1-(k*k-1-i)/d)
    (size : Int) + counts k i j ds

def upper (k : Nat) (C : @& Array (List Nat)) (u w : Int) (D : Nat → Int)
    (i j : Nat) : Int :=
  let t (r : Nat) : Int := if k+1 ∣ r then 1 else 0
  u * counts k i j (C[j-i]?.getD []) + w * (t i * t j) - if i=j then D i else 0

def cached (k : Nat) (C : Array (List Nat)) (u w : Int) (D : Nat → Int) (i j : Nat) : Int :=
  if i ≤ j then upper k C u w D i j else upper k C u w D j i

/-- Compute and check a prefix of one column. The sign conversion is
accepted only if reading back the bytes recovers the required integer. -/
def extend (s : Int) (A : Block) (T : Table) (j : Nat) :
    Nat → Nat → Row → Option Row
  | 0, _, x => some x
  | fuel+1, i, x =>
    let y := col T i
    let u := nearest (s * A i j - inner y x i) (unpack y i)
    let z := append x u.toInt32
    if unpack z i = u then extend s A T j fuel (i+1) z else none

/-- Check the diagonal and the entire newly completed column. -/
def nextCol (root : Int → Int) (floor s : Int) (A : Block) (T : Table) (j : Nat) :
    Option Row :=
  match extend s A T j j 0 (ByteArray.emptyWithCapacity (4*(j+1))) with
  | none => none
  | some x =>
    let a := s*A j j - inner x x j - floor
    let u := root a
    let z := append x u.toInt32
    if 0 < a ∧ a < 2^62 ∧ unpack z j = u ∧ squares z (j+1) ≤ 2^62-1
    then some z else none

def complete (root : Int → Int) (floor s : Int) (A : Block) :
    Nat → Nat → Table → Option Table
  | 0, _, T => some T
  | fuel+1, j, T =>
    match nextCol root floor s A T j with
    | none => none
    | some z => complete root floor s A fuel (j+1) (T.push z)

def runBlock (root : Int → Int) (floor : Int) (n : Nat) (A : Block) : Bool :=
  let s := chooseScale n A
  decide (0 < s ∧ 4*n < 4294967296) && (complete root floor s A n 0 #[]).isSome

def confirm (root : Int → Int) (floor : Nat → Int)
    (k : Nat) (u w : Int) (D : Nat → Int) : Bool :=
  let A := cached k (steps k) u w D
  let z := k^2 / 2
  runBlock root (floor (z+1)) (z+1) (plus z A) && runBlock root (floor z) z (minus z A)

end Erdos176.Goss.Pivots.Packed
