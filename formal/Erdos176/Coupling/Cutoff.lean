import Erdos176.Coupling.Cases

/-! Lengths 159 and 181 and every length from 202, without large matrix calculations. -/
namespace Erdos176.Coupling
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Interior Grid Trim Interlace

lemma at159 (safe : Safe (159^2) 159 f) : False :=
  apply_valid safe (by decide) (by decide) check159_5
    (fun _ hj => Odd.strip_odd safe (by decide : 2≤5) (by decide) (by decide) (by decide) (by omega))

lemma at181 (safe : Safe (181^2) 181 f) : False :=
  apply_valid safe (by decide) (by decide) check181_7
    (fun _ hj => Odd.strip_odd safe (by decide : 2≤7) (by decide) (by decide) (by decide) (by omega))

lemma alternate {M₀ M₁ M₂ t₀ t₁ t₂ C₀ C₁ C₂ : ℕ}
    (safe : Safe (k^2) k f) (hk : 25 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hc : Nat.Coprime 3 (k+1))
    (p₀ : valid k M₀ t₀ C₀ 20 (Diagonal.price k))
    (p₁ : valid k M₁ t₁ C₁ 20 (secondPrice k))
    (p₂ : valid k M₂ t₂ C₂ (27*((k:ℤ)+1)) (Truncation.joint k)) : False := by
  rcases le_total ((k:ℤ)+1) (2*imbalance (maincol k f)) with h0|h0
  · exact apply_valid safe (by omega) (by omega) p₀
      (fun _ hj => Diagonal.tilted_rows safe hk hp hh hc h0 hj)
  rcases le_total ((k:ℤ)+1) (2*imbalance (second k h f)) with h1|h1
  · exact apply_valid safe (by omega) (by omega) p₁
      (fun _ hj => moved_rows safe hk hp hh hc h1 hj)
  exact apply_valid safe (by omega) (by omega) p₂
    (fun _ hj => Truncation.lower safe (by omega) hp hh hj h0 h1)

theorem one (safe : Safe (k^2) k f) (hk : 202 ≤ k) (hm : k%4=1) : False := by
  by_cases hb : 218 ≤ k
  · exact Truncation.one safe hb hm
  have he : k=205 ∨ k=209 ∨ k=213 ∨ k=217 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact alternate (h:=103) safe (by decide) (by decide) (by decide) (by decide)
      check205_main check205_shifted check205_light
  · exact Mirror.divisor3 safe (by decide) (by decide)
  · exact alternate (h:=107) safe (by decide) (by decide) (by decide) (by decide)
      check213_main check213_shifted check213_light
  · exact alternate (h:=109) safe (by decide) (by decide) (by decide) (by decide)
      check217_main check217_shifted check217_light

theorem three (safe : Safe (k^2) k f) (hk : 202 ≤ k) (hm : k%4=3) : False := by
  by_cases hb : 218 ≤ k
  · exact Truncation.three safe hb hm
  have he : k=203 ∨ k=207 ∨ k=211 ∨ k=215 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact Mirror.divisor3 safe (by decide) (by decide)
  · exact apply_valid safe (by decide) (by decide) check207_even
      (fun _ hj => Quartets.even_price safe (by decide) (h:=104) (by decide) (by decide) hj)
  · exact apply_valid safe (by decide) (by decide) check211_even
      (fun _ hj => Quartets.even_price safe (by decide) (h:=106) (by decide) (by decide) hj)
  · exact Mirror.divisor3 safe (by decide) (by decide)

#print axioms one
#print axioms three
#print axioms at159
#print axioms at181

end Erdos176.Coupling
