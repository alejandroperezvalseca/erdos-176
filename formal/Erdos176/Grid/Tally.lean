import Erdos176.Grid.Role

/-! The short test needs two roles and the rest of the test needs four. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def atThree (w : ZMod p → ℤ) (d : ZMod p) := decide (w (mult p 3 d)=w d)

def shortCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  role k w f (initial w) 1 (fun _ => true) i j +
    role k w f (initial w) 2 (fun _ => false) i j

def lateCost (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :=
  role k w f (later w) 1 (fun _ => true) i j +
    role k w f (later w) 2 (fun _ => true) i j +
    role k w f (later w) 3 (atThree w) i j +
    role k w f (later w) 4 (fun _ => false) i j

variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma cost_pos (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) (i j : ℕ) :
    0 ≤ shortCost k w f i j ∧ 0 ≤ lateCost k w f i j := by
  unfold shortCost lateCost
  constructor <;> repeat' first | apply add_nonneg | apply role_nonneg

lemma one_sector (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) {S : Finset (ZMod (k+1))} (hs : separate S h) :
    2*(∑ i ∈ range k, ∑ j ∈ range k, role k w f S 1 (fun _ => true) i j) ≤
      distance k w f + ((k:ℤ)+1) := by
  have he := role_limit w f S 1 (fun _ => true) hk
    (by intro; simp [valid]) (by rw [times_one]; exact Set.injOn_id _)
  rw [times_one,image_id] at he
  linarith only [he,sector_limit safe (by omega) hp hw ha hs]

lemma tally_short (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) :
    2*(∑ i ∈ range k, ∑ j ∈ range k, shortCost k w f i j) ≤
    3*distance k w f + ((k:ℤ)+1) := by
  have h1 := one_sector safe hk hp hw ha (initial_sep hp hw ha)
  have h2 := role_limit w f (initial w) 2 (fun _ => false) hk
    (by intro; simp [valid]) (double_injective hp (initial_sep hp hw ha))
  have h3 := h2.trans (whole_limit w f _)
  simp only [shortCost,sum_add_distrib]
  linarith only [h1,h3]

lemma tally_odd (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) (hh : h%2=1) :
    (∑ i ∈ range k, ∑ j ∈ range k, shortCost k w f i j) ≤
      distance k w f + ((k:ℤ)+1) := by
  have h1 := one_sector safe hk hp hw ha (initial_sep hp hw ha)
  have h2 := role_limit w f (initial w) 2 (fun _ => false) hk
    (by intro; simp [valid]) (double_injective hp (initial_sep hp hw ha))
  have h3 := sector_limit safe (by omega) hp hw ha (even_sep hp hh (initial w) 2 (Or.inl rfl))
  simp only [shortCost,sum_add_distrib]
  linarith only [h1,h2,h3]

lemma tally_late (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    (∑ i ∈ range k, ∑ j ∈ range k, lateCost k w f i j) ≤
      2*(distance k w f + ((k:ℤ)+1)) := by
  have hs := later_sep hp hw ha
  have h1 := one_sector safe hk hp hw ha hs
  have h2 := role_limit w f (later w) 2 (fun _ => true) hk
    (by intro; simp [valid]) (double_injective hp hs)
  have h3 := role_limit w f (later w) 3 (atThree w) hk
    (by intro;unfold valid; omega) (triple_injective hc).injOn
  have h4 := role_limit w f (later w) 4 (fun _ => false) hk
    (by intro; simp [valid]) (four_injective hp hw ha)
  have h5 := sector_limit safe (by omega) hp hw ha (even_sep hp hh (later w) 2 (Or.inl rfl))
  have h6 := sector_limit safe (by omega) hp hw ha (triple_sep hp hs hc)
  have h7 := sector_limit safe (by omega) hp hw ha (even_sep hp hh (later w) 4 (Or.inr rfl))
  simp only [lateCost,sum_add_distrib]
  linarith only [h1,h2,h3,h4,h5,h6,h7]


end Erdos176.Grid
