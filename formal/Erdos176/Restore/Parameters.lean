import Erdos176.Restore.Signal
import Erdos176.Restore.Height
import Erdos176.Smooth.Settings

/-! Sharper weights and the exact rounded cost fit the same projection test. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Smooth

def restored (k j : ℕ) : ℤ :=
  (under k (128*((k+1)*(k-1)-4*j*k)):ℤ)-8*((k:ℤ)+1)

lemma restored_ok (hk : 3≤k) (hj : 4*(j+1)≤k+1) :
    (8*((k:ℤ)+1)+restored k j)^2 ≤ 128*(((k:ℤ)+1)*(k-1)-4*j*k) := by
  have hh : 4*j*k ≤ (k+1)*(k-1) := by
    calc
      _ ≤ (k-1)*k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega)
  rw [show 8*((k:ℤ)+1)+restored k j =
    (under k (128*((k+1)*(k-1)-4*j*k)):ℤ) by unfold restored;ring]
  have he := Int.ofNat_le.mpr (under_le k (128*((k+1)*(k-1)-4*j*k)))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_sub (by omega : 1≤k)] at he
  push_cast at he
  exact he

def setting (k M t C : ℕ) : Choice :=
  {setup k M t C with
   w := restored k
   cost := rounded k M (coeffV M t) }

def valid (k M t C : ℕ) (den : ℤ) (b : ℕ → ℤ) : Prop :=
  8*M ≤ k+1 ∧
  (setting k M t C).Pass k den b (allocation (setting k M t C) k)

instance (k M t C : ℕ) (den : ℤ) (b : ℕ → ℤ) : Decidable (valid k M t C den b) := by
  unfold valid
  infer_instance

lemma apply_valid {t C : ℕ} {den : ℤ} {b : ℕ → ℤ} (safe : Safe (k^2) k f) (hk : 3 ≤ k)
    (ok : valid k M t C den b)
    (hb : ∀ j, 4*(2*j+2) ≤ k+1 → b j ≤ den*variance k j f) : False := by
  obtain ⟨hm,ht⟩ := ok
  refine Choice.exclude _ safe hk ht (fun i => Nat.cast_nonneg _) coeffU_sum
    (coeffV_pos M t) (by simp [setting,setup,coeffV]) ?_
    (bound safe (by omega) (by omega : 4*M ≤ k+1) (coeffV_pos M t)) ?_
  · intro j hj _
    change j < M at hj
    exact test_floor safe (by omega) (by omega) (restored_ok hk (by omega))
  intro j hj
  change j < M at hj
  exact hb j (by omega)

#print axioms apply_valid

end Erdos176.Restore
