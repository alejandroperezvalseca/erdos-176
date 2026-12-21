import Erdos176.Goss.BatchProof

/-!
Run 'lake lean CheckBatch.lean' in formal. This diagnostic compares the
entire byte representation of two independently constructed tables for
small blocks. The proof files do not import these checks or read the table.
-/
namespace Erdos176.Goss.Pivots.Packed.Batch

def inspectBlock (n : ℕ) (A : Block) (test : Bool) : IO ℤ := do
  let s := chooseScale n A
  let some T := bundled pivot (reserve n) s A (n%4) (n/4) 0 #[]
    | throw <| IO.userError s!"construction failed in dimension {n}"
  if test then
    let some U := complete pivot (reserve n) s A n 0 #[]
      | throw <| IO.userError "the single-column calculation failed"
    unless T.size = n ∧ U.size = n do throw <| IO.userError "wrong size"
    for j in [0:n] do
      unless (col T j).data == (col U j).data do
        throw <| IO.userError s!"different bytes in column {j}"
      unless (budget (col T j) (j+1) 0 : ℤ) = squares (col T j) (j+1) do
        throw <| IO.userError s!"different sum of squares in column {j}"
  let mut smallest : ℤ := 2^62
  for i in [0:n] do
    smallest := min smallest (factor T i i)
  return smallest

def inspectLength (k : ℕ) : IO String := do
  let z := k^2 / 2
  let C := steps k
  let A := cached k C (2*mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)
  let a ← inspectBlock (z+1) (plus z A) (k ≤ 39)
  let b ← inspectBlock z (minus z A) (k ≤ 39)
  return s!"{k} {a} {b}"

def boundaryTests : IO Unit := do
  let empty := ByteArray.empty
  let tryOne (c : Int64) (n : ℕ) (s d : ℤ) :=
    update n (Int64.ofInt n) c s d 0 empty
  for d in [1,2,3,7,256,2147483647] do
    for v in [-4611686018427387903,-17,-3,-1,0,1,3,17,4611686018427387903] do
      let q := nearest v d
      match tryOne (Int64.ofInt (-v)) 1 0 d with
      | none =>
        if -2147483648 ≤ q ∧ q < 2147483648 then
          throw <| IO.userError "rejected a valid rounded coefficient"
      | some z =>
        unless unpack z 0 = q do throw <| IO.userError "wrong rounded coefficient"
  for c in [-4611686018427387904,4611686018427387904] do
    unless (tryOne c 1 0 2147483647).isNone do throw <| IO.userError "dot product outside range"
  for d in [-1,0,2147483648] do
    unless (tryOne 0 1 0 d).isNone do throw <| IO.userError "denominator outside range"
  unless (tryOne 4611686018427387903 2 2305843009213693952 1).isNone do
    throw <| IO.userError "coefficient product outside range"

def compareBatch : IO Unit := do
  boundaryTests
  let table ← IO.FS.lines "../resultados/goss.txt"
  let lengths := ((List.range 19).map (fun i => 3+2*i)) ++ [47,63,79]
  for k in lengths do
    let row ← inspectLength k
    unless table[(k-3)/2]? = some row do
      throw <| IO.userError s!"mismatch at k={k}, Lean got {row}"
    IO.println row
  IO.println s!"All {lengths.length} pivot pairs and all bytes through 39 agree."

#eval compareBatch

end Erdos176.Goss.Pivots.Packed.Batch
