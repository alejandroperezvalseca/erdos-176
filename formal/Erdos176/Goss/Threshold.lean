import Erdos176.Cert.Exact
import Mathlib.Data.Nat.Lattice

/-! The least forcing length at discrepancy two. -/
namespace Erdos176

/-- N(k,2). The forcing set is nonempty for k ≥ 2. -/
noncomputable def N₂ (k : ℕ) : ℕ := sInf {n : ℕ | ForcesTwo n k}

theorem N₂_le {k n : ℕ} (h : ForcesTwo n k) : N₂ k ≤ n :=
  Nat.sInf_le (s:={n : ℕ | ForcesTwo n k}) h

theorem N₂_forces_of {k n : ℕ} (h : ForcesTwo n k) : ForcesTwo (N₂ k) k :=
  Nat.sInf_mem (s:={n : ℕ | ForcesTwo n k}) ⟨n,h⟩

theorem N₂_eq_of {k b : ℕ} (h : ∀ n : ℕ, ForcesTwo n k ↔ b ≤ n) : N₂ k = b := by
  have hb := (h b).mpr le_rfl
  exact le_antisymm (N₂_le hb) ((h _).mp (N₂_forces_of hb))

end Erdos176
