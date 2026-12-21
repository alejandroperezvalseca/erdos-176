import Erdos176.Goss.BatchProof

/-! One finite evaluation supplies a theorem on a range of odd lengths. -/
namespace Erdos176.Goss
open Pivots

theorem batch_bounds (a count k : ℕ) (hk : 3 ≤ k) (ho : k%2=1)
    (ht : (List.range count).all (fun t => Packed.Batch.certify (a+2*t)))
    (i : ℕ) (hi : i < count) (he : a+2*i = k) : ForcesTwo (k^2) k := by
  refine Packed.Batch.certify_sound hk ho ?_
  rw [← he]
  exact List.all_eq_true.mp ht i (List.mem_range.mpr hi)

end Erdos176.Goss
