import Erdos176.Goss.Replay

/-!
Run `lake lean CheckPivots.lean` inside formal. This is a diagnostic
comparison with the public table. The theorem files do not import this file
or read the table.
-/
namespace Erdos176.Goss.Pivots

def minimumPivot (n : ℕ) (A : Block) : ℤ := Id.run do
  let t := propose n (chooseScale n A) A
  let mut smallest : ℤ := 2^62
  for i in [0:n] do
    smallest := min smallest (factors t i i)
  return smallest

def pairOfPivots (k : ℕ) : ℤ × ℤ :=
  let z := k^2 / 2
  (minimumPivot (z+1) (plus z (fast k)), minimumPivot z (minus z (fast k)))

def comparePivots : IO Unit := do
  let table ← IO.FS.lines "../resultados/goss.txt"
  for i in [0:16] do
    let k := 3+2*i
    let (a,b) := pairOfPivots k
    let row := s!"{k} {a} {b}"
    unless table[i]? = some row do
      throw <| IO.userError s!"mismatch at k={k}, Lean got {row}"
    IO.println row
  IO.println "All 16 pairs of minimum pivots agree."

#eval comparePivots

end Erdos176.Goss.Pivots
