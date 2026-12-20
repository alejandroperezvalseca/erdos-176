import Erdos176.Mersenne
import Erdos176.Upper31

/-! The exact threshold for 31. Only the upper bound uses native_decide. -/
namespace Erdos176

theorem exact31 (n : ℕ) : ForcesTwo n 31 ↔ 961 ≤ n := by
  constructor
  · intro h
    exact le_of_not_gt fun hlt => lower31 n hlt h
  · intro hn f hf
    obtain ⟨a,d,ha,hd,he,h⟩ := upper31 f (fun i h1 h2 => hf i h1 (le_trans h2 hn))
    exact ⟨a,d,ha,hd,le_trans he hn,h⟩

end Erdos176
#print axioms Erdos176.exact31
