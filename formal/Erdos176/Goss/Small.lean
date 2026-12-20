import Erdos176.Goss.Reduction

/-! Four small odd cases via the existing formally verified integer checker.
The weights come from the same formulas as the C++ test with an extra unit
subtracted on each diagonal, and a common scaling for the integer residual. -/
namespace Erdos176.Goss
open Cert

def cap (k : ℕ) := if k=3 then 5 else if k=5 then 10 else if k=7 then 18 else
  if k=9 then 10 else k-1

def bonus (k : ℕ) := if k=3 ∨ k=5 then 3 else if k=7 then 13 else
  if k=9 then 7 else k

def edge (k : ℕ) := if k=3 ∨ k=5 then 2 else if k=7 ∨ k=9 then 4 else k-3

def weight (k i : ℕ) : ℤ :=
  let e := if k=7 ∨ k=9 then 1 else 0
  let t := min (cap k) (min (i+1+e) (k^2-i+e))
  (t:ℤ) + if i%((k+1)/2)=0 then (bonus k:ℤ) else 0

def factor (k : ℕ) : ℤ :=
  if k < 11 then ((List.range (k^2)).map (weight k)).sum else 1

def apTerms (k : ℕ) :=
  let w := factor k * 10^18
  (starts (k^2) k).map (fun p => (p,w*(if p.2=k+1 then (edge k:ℤ) else 2)))

def coordTerms (k : ℕ) :=
  let s : ℤ := if k < 11 then (k^3+k+edge k:ℕ) else 1
  let e : ℤ := if k < 11 then 1 else 0
  (List.range (k^2)).map (fun i => (i,-(s*weight k i+e)*10^18))

def gap (k : ℕ) [NeZero (k^2)] :=
  margin (assemble (k^2) k (apTerms k) (coordTerms k) [])

theorem by_gap (k : ℕ) [NeZero (k^2)] (ho : (k:ℤ)%2=1) (h : 0 < gap k) :
    ForcesTwo (k^2) k :=
  sufficient k ho (apTerms k) (coordTerms k) [] h

set_option maxHeartbeats 0

theorem upper3 : ForcesTwo (3^2) 3 := by_gap 3 (by decide) (by native_decide)
theorem upper5 : ForcesTwo (5^2) 5 := by_gap 5 (by decide) (by native_decide)
theorem upper7 : ForcesTwo (7^2) 7 := by_gap 7 (by decide) (by native_decide)
theorem upper9 : ForcesTwo (9^2) 9 := by_gap 9 (by decide) (by native_decide)

/-- A single (still open) sufficient condition for all remaining lengths. -/
theorem of_large_odd (hQ : ∀ k : ℕ, 11 ≤ k → k%2=1 → Nonnegative k)
    (k : ℕ) (hk : 2 ≤ k) : ForcesTwo (k^2) k := by
  by_cases he : k%2=0
  · exact even_case k hk he
  by_cases hl : 11 ≤ k
  · exact of_nonnegative k (by omega) (by omega) (hQ k hl (by omega))
  have : k=3 ∨ k=5 ∨ k=7 ∨ k=9 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact upper3
  · exact upper5
  · exact upper7
  · exact upper9

end Erdos176.Goss
#print axioms Erdos176.Goss.of_large_odd
