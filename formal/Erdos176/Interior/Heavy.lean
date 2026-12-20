import Erdos176.Interior.Light
import Erdos176.Interior.Shared

/-! A diagonal with large alternating sum forces many errors. -/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap
variable {p h : ℕ} [NeZero p] {w G : ZMod p → ℤ}
set_option maxHeartbeats 650000

lemma tilt_count (hp : p=2*h) (hw : binary w) (ha : anti w h) (hh : h%2=1)
    (hg : binary G) :
    amount G (doubles w)+(2*imbalance G-(p:ℤ))*(evenFirst w).card ≤
      amount G (initial w) := by
  have hc := sum_floor hp hw ha hh (delta G) 1 1 (imbalance G) (fun _ _ => le_rfl)
    (fun _ hd => by rw [one_mul]; exact (twist_bounds hp hh hg hd).2)
  unfold amount at *
  linarith only [hc,show (∑ d ∈ evenFirst w, delta G d) ≤
    ((p:ℤ)-imbalance G)*(evenFirst w).card from first_ceiling hp hh hg w]

lemma high_aux (p g e T a D : ℤ) (hp : 260 ≤ p) (hl : p ≤ 2*g) (hu : g ≤ p)
    (ht : p^2-4 ≤ 2*T) (he : 4*e=2*T-g^2)
    (hi : e+(2*g-p)*a ≤ 2*D+20*p) (hy : T ≤ e+p*a+4*D+22*p) :
    3*p^2 ≤ 40*(D+8*p) := by
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ p by omega)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*g-p by omega)
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ g by omega)
  have h4 := congrArg (fun z => (p-g)*z) he
  have hx := mul_nonneg (show 0 ≤ 10*g-5*p by omega) (sq_nonneg (4*g-3*p))
  have hz := mul_nonneg (show 0 ≤ 2*p-2*g by omega) (sq_nonneg p)
  have hs := mul_nonneg (show 0 ≤ 10*p by omega) (sq_nonneg (4*g-3*p+80))
  have hm := mul_nonneg (show 0 ≤ p-260 by omega) (sq_nonneg p)
  have hn := mul_le_mul_of_nonneg_right hp (show 0 ≤ p by omega)
  apply le_of_mul_le_mul_left _ (show 0 < 8*g-2*p by omega)
  linarith only [h1,h2,h3,h4,hx,hz,hs,hm,hn,hu,hp]

section
variable {k : ℕ} {f : ℕ → ℤ} {u : ZMod (k+1) → ℤ}

lemma heavy (safe : Safe (k^2) k f) (hk : 259 ≤ k) (hp : k+1=2*h)
    (hw : binary u) (ha : anti u h) (hh : h%2=1) (hc : Nat.Coprime 3 (k+1))
    (hl : (k:ℤ)+1 ≤ 2*imbalance (maincol k f)) :
    3*((k:ℤ)+1)^2 ≤ 40*(distance k u f+8*((k:ℤ)+1)) := by
  let F := maincol k f
  have hg : binary F := fun _ => safe.sign _
  have hx := sum_limit (flipped_binary hg) 0
  have hx' := (delta_bounds (flipOdd F) 0).1
  have hy := tilt_count hp hw ha hh hg
  have hz := missing_mass hp hw ha hg
  have he := even_total hp hw ha hh hg
  have hb := (border_count hw hg (initial u)).2
  change _ ≤ 2*initialCount k u f+4*(k:ℤ) at hb
  simp only [Nat.cast_add,Nat.cast_one] at hx hy hz
  refine high_aux _ (imbalance F) (amount F (doubles u)) (amount F univ)
    (evenFirst u).card _ (by omega) hl ?_ (large_total safe (by omega)) he ?_ ?_
  · unfold imbalance
    omega
  · linarith only [hy,hb,initial_limit safe (by omega) u,tally_odd safe (by omega) hp hw ha hh]
  · have hh' : amount F (oddFail u) ≤ 4*distance k u f+22*k+4 :=
      odd_limit safe (by omega) hp hw ha hh hc
    linarith only [hz,hh']

end
end Erdos176.Interior
