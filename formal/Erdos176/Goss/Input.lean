import GramBatch
import Batteries.Data.Nat.Basic

/-!
Numerical input for lengths at least 11. The separate input module lets
large computations run without keeping all the imports of the proof loaded.
See InputProof.lean for the agreement with the general criterion.
-/
namespace Erdos176.Goss.Input

def diagonal (k i : Nat) : Int :=
  let b := if k < 185 then k-1 else k-2
  let c : Int := if k < 185 then k else (3*(k:Int)-1)/2
  Int.ofNat (min b (min (i+1) (k^2-i))) + if (k+1)/2 ∣ i then c else 0

def check (k : Nat) : Bool :=
  let last : Int := if k < 185 then (k:Int)-3 else (3*(k:Int)-13)/2
  Pivots.Packed.Batch.confirm (fun a => Nat.sqrt a.toNat) (fun n => ((n:Int)-1)*2^30+1)
    k 2 last (diagonal k)

end Erdos176.Goss.Input
