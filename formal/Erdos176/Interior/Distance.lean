import Erdos176.Interior.Volume

/-!
For odd half-periods, either the capped count from the first test is
large or many individual signs differ from the predicted word. In the
latter case at most two rows per layer can be discarded in each column.
-/
namespace Erdos176.Interior
open Finset Four Stability Cycle Grid Cap Center
variable {k h j : ℕ} {f : ℕ → ℤ} {w : ZMod (k+1) → ℤ}
set_option maxHeartbeats 650000

def first (k h : ℕ) (f : ℕ → ℤ) :=
  (k:ℤ)^2-1 ≤ 6*volume (maincol k f) (initial (model k h f))

def second (k h : ℕ) (f : ℕ → ℤ) :=
  (k:ℤ)^2-125*k-18 ≤ 16*distance k (model k h f) f

lemma alternative (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (hh : h%2=1) (hc : Nat.Coprime 3 (k+1)) :
    first k h f ∨ second k h f := by
  let w := model k h f
  have hw : binary w := model_binary k h f
  have ha : anti w h := model_anti hp f
  have hg : binary (maincol k f) := fun _ => safe.sign _
  rcases odd_alternative hp hw ha hg hh with h1|h2
  · left
    change (k:ℤ)^2-1 ≤ 6*volume (maincol k f) (initial w)
    linarith only [h1,full_lower safe (by omega)]
  · right
    rw [Nat.cast_add,Nat.cast_one] at h2
    have hi := (border_count hw hg (initial w)).2
    have hj := (border_count hw hg (later w)).2
    change _ ≤ 2*initialCount k w f+4*(k:ℤ) at hi
    change _ ≤ 2*laterCount k w f+4*(k:ℤ) at hj
    change (k:ℤ)^2-125*k-18 ≤ 16*distance k w f
    linarith only [h2,hi,hj,full_lower safe (by omega),initial_limit safe hk w,
      later_limit safe hk w,tally_odd safe hk hp hw ha hh,tally_late safe hk hp hw ha hh hc,
      Nat.cast_nonneg (α:=ℤ) k]

lemma strip_first (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h)
    (h1 : first k h f) (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-147-28*j)*k^2 ≤ 12*variance k j f := by
  have hu := from_volume safe hk hp hj (r:=6) (by decide) h1
  have hl : 0 ≤ (16*(j:ℤ)^2+104*j)*6*k + 287*k + (4*j+3)*(1+6*(4*j+24)) := by positivity
  linarith only [hu,hl]

lemma strip_distance (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) {b : ℕ} (hb : b<k+1) :
    2*((k:ℤ)-4*j-3)*(misses k (model k h f) f b-2*j) ≤ spread k j f b := by
  let w := model k h f
  let g := mask k j w f
  let m := misses k w g b
  have hw : binary w := model_binary k h f
  have hu : 2*misses k w f b ≤ (k:ℤ)+1 := by
    by_cases h : b<h
    · exact (nearest_half safe hk hp b h).1
    have hh := (nearest_half safe hk hp (b-((k+1)/2)) (by omega)).2
    rwa [show _+(b-((k+1)/2))=b by omega] at hh
  have ha : 0 ≤ m := misses_nonneg _ _ _
  have hx : 2*m ≤ (k:ℤ)+1 := by
    have hh : m ≤ misses k w f b := fewer _ _ _ _ _
    omega
  have he : 2*m = (height k j:ℤ)-w b*column k j f b :=
    misses_in hw safe.sign (by omega) hb
  have he' := congrArg (fun x : ℤ => ((height k j:ℤ)-x)^2) he
  have hs : misses k w f b - 2*j ≤ m := by
    apply sub_le_iff_le_add.mpr
    exact fewer_lower hw safe.sign (by omega) hb
  refine le_trans (mul_le_mul_of_nonneg_left hs (by omega : (0:ℤ) ≤ 2*(k-4*j-3:ℤ))) ?_
  have hq := mul_nonneg ha (show 0 ≤ (k:ℤ)+1-2*m by omega)
  rw [height_int (by omega : 2*j<k)] at he'
  rw [spread,height_int (by omega : 2*j<k)]
  rcases hw b with hg|hg <;> rw [hg] at he' <;> linarith only [he',hq]

lemma strip_second (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (h2 : second k h f) (hj : 4*(2*j+2) ≤ k+1) :
    ((k:ℤ)-128-36*j)*k^2 ≤ 8*variance k j f := by
  have hs := sum_le_sum (s:=range (k+1))
    (fun _ hb => strip_distance safe hk hp hj (mem_range.mp hb))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← distance_split] at hs
  push_cast at hs
  unfold second at h2
  have hu := mul_le_mul_of_nonneg_left h2 (show (0:ℤ) ≤ k-4*j-3 by omega)
  have hl : 0 ≤ (128*(j:ℤ)^2+564*j+357)*k + (4*j+3)*(18+32*j) := by positivity
  unfold variance
  linarith only [hs,hu,hl]

end Erdos176.Interior
