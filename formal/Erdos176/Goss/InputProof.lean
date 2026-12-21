import Erdos176.Goss.Input
import Erdos176.Goss.BatchProof

/-! Equality between the lightweight numerical input and the matrix computation. -/
namespace Erdos176.Goss.Input
open Pivots

theorem agrees {k : ℕ} (hk : 11 ≤ k) : check k = Packed.Batch.certify k := by
  have h1 : ¬ (k=3 ∨ k=5) := by omega
  have h2 : ¬ (k=7 ∨ k=9) := by omega
  simp only [check,Packed.Batch.certify,mult,diagScale,
    raw,shape,terminal,offset,extra,cutoff,if_neg (not_lt.mpr hk),if_neg h1,if_neg h2,
    if_neg (by omega : k ≠ 3),if_neg (by omega : k ≠ 5),if_neg (by omega : k ≠ 7),
    if_neg (by omega : k ≠ 9),mul_one,one_mul,Nat.add_zero]
  rfl

theorem sound {k : ℕ} (hk : 11 ≤ k) (ho : k%2=1) (h : check k) : ForcesTwo (k^2) k :=
  Packed.Batch.certify_sound (by omega) ho ((agrees hk) ▸ h)

end Erdos176.Goss.Input

#print axioms Erdos176.Goss.Input.sound
