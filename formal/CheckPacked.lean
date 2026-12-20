import Erdos176.Goss.Certification

/-!
Run `lake lean CheckPacked.lean` inside formal. This optional diagnostic
compares the two minimum pivots with the published table. It also checks
that replacing a column by an empty byte array or modifying the first
pivot makes the two-pass checker reject the certificate. No proof file
imports this comparison or reads the table.
-/
namespace Erdos176.Goss.Pivots.Packed

def inspectBlock (n : ℕ) (A : Block) (test : Bool) : IO ℤ := do
  let s := chooseScale n A
  let some T := complete pivot (reserve n) s A n 0 #[]
    | throw <| IO.userError s!"construction failed in dimension {n}"
  if test then
    let valid := check pivot (reserve n) n s A
    unless valid T do
      throw <| IO.userError "the independent pass rejected a valid table"
    if valid (T.set! (n-1) ByteArray.empty) then
      throw <| IO.userError "accepted a truncated last column"
    let changed := append ByteArray.empty ((factor T 0 0 + 1).toInt32)
    if valid (T.set! 0 changed) then
      throw <| IO.userError "accepted a wrong initial pivot"
  let mut smallest : ℤ := 2^62
  for i in [0:n] do
    smallest := min smallest (factor T i i)
  return smallest

def inspectLength (k : ℕ) : IO String := do
  let z := k^2 / 2
  -- Bind the list of steps here, as in confirm, so both blocks share it.
  let C := steps k
  let A := cached k C (2*mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)
  let a ← inspectBlock (z+1) (plus z A) (k ≤ 19)
  let b ← inspectBlock z (minus z A) (k ≤ 19)
  return s!"{k} {a} {b}"

def comparePacked : IO Unit := do
  let table ← IO.FS.lines "../resultados/goss.txt"
  let lengths := ((List.range 19).map (fun i => 3+2*i)) ++ [47,63]
  for k in lengths do
    let row ← inspectLength k
    unless table[(k-3)/2]? = some row do
      throw <| IO.userError s!"mismatch at k={k}, Lean got {row}"
    IO.println row
  IO.println s!"All {lengths.length} pairs agree. All 36 corruption tests passed."

#eval comparePacked

end Erdos176.Goss.Pivots.Packed
