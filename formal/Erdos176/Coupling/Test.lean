import Erdos176.Coupling.Refine

/-! One integer comparison for each of the possible variance floors. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {H J u z a den : ℤ} {t C : ℕ} {w : ℕ → ℤ}

def Pass (g : Choice) (k : ℕ) (u z a den : ℤ) (w : ℕ → ℤ) : Prop :=
  1 < g.M ∧ 8*g.M ≤ k+1 ∧ 2*g.L ≤ k ∧ 0 ≤ g.B ∧ 0 ≤ g.C ∧ 0 ≤ g.D ∧
  g.B*k ≤ 6*((k:ℤ)-1)*g.v 1 ∧
  Enough k g.M a (initialCost g k u) (gradient g k z) den (coeff g k) (penalty g k) w

instance (g : Choice) (k : ℕ) (u z a den : ℤ) (w : ℕ → ℤ) :
    Decidable (Pass g k u z a den w) := by
  unfold Pass
  infer_instance

theorem apply_pass (safe : Safe (k^2) k f) (hk : 3≤k) (ho : k%2=1)
    (ok : Pass (Restore.setting k M t C) k u z a den w)
    (hh : bracket k (ends k f) (ends k f) ≤ 2*((k:ℤ)-1)*((k:ℤ)+2)*variance k 0 f-H)
    (hj : bracket k (beyond k f) (beyond k f) ≤ 4*((k:ℤ)-2)*((k:ℤ)-1)*variance k 0 f-J)
    (hr : u+z*variance k 0 f ≤ change k f H J)
    (hw : ∀ j, 4*(2*j+2) ≤ k+1 → w j ≤ den*variance k j f) : False := by
  obtain ⟨hm,hM,hl,hb,hc,hd,hi,he⟩ := ok
  change 8*M ≤ k+1 at hM
  apply exclude safe.sign hk hm he
  · intro j h
    change j < M at h
    exact hw j (by omega)
  refine coupled _ safe hk ho hm (by change 2*M ≤ k;omega) hl
    (fun i => Nat.cast_nonneg _) coeffU_sum (coeffV_pos M t) (by simp [Restore.setting,setup,coeffV])
    hb hc hd ?_ (Restore.bound safe (by omega) (by omega : 4*M ≤ k+1) (coeffV_pos M t))
    hi hh hj hr
  intro j hj' _
  change j < M at hj'
  exact Restore.test_floor safe (by omega) (by omega) (Restore.restored_ok hk (by omega))

def cap (k : ℕ) : ℤ := (k:ℤ)^2*(480+3*(k-1:ℤ))/18

lemma budget_cap (safe : Safe (k^2) k f) (hk : 11≤k) : budget k f ≤ cap k := by
  rw [cap,Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<18)]
  have he := Stability.stability safe (by omega) 6 (by decide) (by omega)
  push_cast at he
  linarith only [he]

def intercept (k : ℕ) : ℤ := -((k:ℤ)-1)*(48*((k:ℤ)+1)*(k-1)+96*cap k)

def rate (k : ℕ) : ℤ := ((k:ℤ)-1)*(2*(k-1:ℤ)+90)

lemma change_lower (safe : Safe (k^2) k f) (hk : 11≤k) (H J : ℤ) :
    intercept k+rate k*variance k 0 f+9*H+J ≤ change k f H J := by
  unfold change intercept rate
  linarith only [mul_le_mul_of_nonneg_left (budget_cap safe hk) (by omega : 0≤(k:ℤ)-1)]

abbrev valid (k M t C : ℕ) (den : ℤ) (w : ℕ → ℤ) :=
  Pass (Restore.setting k M t C) k (intercept k) (rate k) ((k:ℤ)-3) den w

theorem apply_valid (safe : Safe (k^2) k f) (hk : 11≤k) (ho : k%2=1)
    (ok : valid k M t C den w)
    (hw : ∀ j, 4*(2*j+2) ≤ k+1 → w j ≤ den*variance k j f) : False := by
  exact apply_pass (H:=0) (J:=0) safe (by omega) ho ok
    (by simpa only [sub_zero] using ends_square safe (by omega))
    (by simpa only [sub_zero] using beyond_sq safe.sign (by omega))
    (by simpa using change_lower safe hk 0 0) hw

#print axioms apply_valid

end Erdos176.Coupling
