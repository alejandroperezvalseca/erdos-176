import Erdos176.Four.Large
import Erdos176.Goss.Initial

/-! A bound for the full range of lengths. -/
namespace Erdos176.Four
open Finset

lemma enlarge {n n' k : ℕ} (h : ForcesTwo n k) (hle : n ≤ n') :
    ForcesTwo n' k := by
  intro f hf
  obtain ⟨a,d,ha,hd,he,hs⟩ := h f (fun i hi hu => hf i hi (hu.trans hle))
  exact ⟨a,d,ha,hd,he.trans hle,hs⟩

theorem finite_large (k : ℕ) (hk : 33 ≤ k) (ho : k%2=1) :
    ForcesTwo (k^2+k/2) k := by
  intro f hf
  let g (i : ℕ) := if f (i+1)^2=1 then f (i+1) else 1
  have hg : Period.Signs g := by
    intro i
    unfold g
    split
    · exact Cert.sign_of_sq (by assumption)
    · exact Or.inl rfl
  obtain ⟨a,d,hd,he,hs⟩ := large_odd k hk ho g hg
  refine ⟨a+1,d,by omega,hd,by omega,?_⟩
  have eq : ap k g a d = ap k f (a+1) d := by
    apply sum_congr rfl
    intro i hi
    have hh := Nat.mul_le_mul_right d (show i ≤ k-1 by rw [mem_range] at hi; omega)
    rw [show a+1+i*d=a+i*d+1 by omega]
    exact if_pos (hf _ (by omega) (by omega))
  rwa [← eq]

/-- Every length. Only the finite range through 31 uses native computation. -/
theorem all_lengths (k : ℕ) (hk : 2 ≤ k) : ForcesTwo (k^2+k/2) k := by
  by_cases he : k%2=0
  · exact enlarge (Goss.even_case k hk he) (by omega)
  by_cases hl : k ≤ 31
  · exact enlarge (Goss.through31 k hk hl) (by omega)
  exact finite_large k (by omega) (by omega)

end Erdos176.Four
#print axioms Erdos176.Four.finite_large
#print axioms Erdos176.Four.all_lengths
