import Erdos176.Center.Pair
import Erdos176.Center.Strips

/-! Each opposite pair is seen from one endpoint. A matching neighbour is enough to specify which endpoint. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b r t : ℕ} {x y d : ℤ}

lemma secant (_hk : 1 ≤ k) (hx : inside k x) (hy : inside k y)
    (he : y=x+((k:ℤ)+1)*d) {s : ℤ} (hs : 0 ≤ s) (ht : s≤(k:ℤ)+1) :
    inside k (x+s*d) := by
  unfold inside at *
  rcases le_total d 0 with h|h
  · have := mul_nonpos_of_nonneg_of_nonpos hs h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h
    constructor <;> linarith
  · have := mul_nonneg hs h
    have := mul_nonneg (sub_nonneg.mpr ht) h
    constructor <;> linarith

lemma neighbor_gain (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : inside k x)
    (hy : inside k y) (he : y=x+((k:ℤ)+1)*d) :
    1-atIdx f x*atIdx f y ≤ gain k f x d-atIdx f x*atIdx f (x+d)+1 := by
  by_cases hn : d=0
  · subst d
    simp only [mul_zero,add_zero] at he
    subst y
    rcases at_sign safe.sign x with h|h <;> simp [gain,h]
  have hu := secant hk hx hy he (s:=2) (by omega) (by omega)
  have he' : x+2*d+((k-1:ℕ):ℤ)*d=y := by
    rw [he,Nat.cast_sub hk,Nat.cast_one]
    ring
  have hh := abs_le.mp (signed_small safe _ d hn hu.1 hu.2
    (by rw [he'];exact hy.1) (by rw [he'];exact hy.2))
  have hz : window k f (x+d) d =
      (∑ i ∈ range k, f (x+2*d+i*d).toNat)+atIdx f (x+d) := by
    rw [window,sum_range_succ']
    have h1 (i : ℕ) : x+d+((i+1:ℕ):ℤ)*d=x+2*d+i*d := by push_cast;ring
    simp only [h1,atIdx,Nat.cast_zero,zero_mul,add_zero]
  have hw := window_move k f x d
  rw [← he,hz] at hw
  rw [gain,if_neg hn]
  rcases at_sign safe.sign x with h|h <;> rw [h] at hw ⊢ <;> linarith

lemma cells_step (j b r t k : ℕ) :
    cell k j b t=cell k j b r+((k:ℤ)+1)*((t:ℤ)-r) := by
  unfold cell
  ring

lemma cell_sum (hk : 1 ≤ k) (hb : b<k+1) (hr : r<height k j)
    (P : ℤ → ℤ) (hp : ∀ d ∈ steps k (cell k j b r), 0≤ P d) :
    (∑ t ∈ range (height k j), P ((t:ℤ)-r)) ≤ ∑ d ∈ steps k (cell k j b r), P d := by
  have hi : Set.InjOn (fun t : ℕ => (t:ℤ)-r) ↑(range (height k j)) := by
    intro a _ e _ h
    dsimp at h
    omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun d hd _ => hp d hd)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  exact (mem_steps hk).mpr (secant hk (core_in (cell_core hb hr))
    (core_in (cell_core hb (mem_range.mp ht))) (cells_step _ _ _ _ _) (by omega) (by omega))

lemma count_row (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hb : b<k+1) (hr : r<height k j) :
    (height k j:ℤ)-((k:ℤ)+1)-atIdx f (cell k j b r)*column k j f b ≤
      count k f (cell k j b r) := by
  let x := cell k j b r
  let P (d : ℤ) := gain k f x d-atIdx f x*atIdx f (x+d)+1
  have hx := cell_core hb hr
  have hp (d : ℤ) (hd : d ∈ steps k x) : 0 ≤ P d := by
    have hh := gain_nonneg safe hk (core_in hx) hd
    unfold P
    rcases at_sign safe.sign x with h|h <;> rcases at_sign safe.sign (x+d) with h'|h' <;>
      rw [h,h'] <;> linarith
  have hh := sum_le_sum (s:=range (height k j)) (fun t ht =>
    neighbor_gain safe hk (core_in hx) (core_in (cell_core hb (mem_range.mp ht)))
      (cells_step j b r t k))
  have hh' := hh.trans (cell_sum hk hb hr P hp)
  have h1 := row_balance safe hk hx (by unfold height at hr;omega) (s:=1) (by omega)
    (by omega) (by omega)
  have h2 : (steps k x).card=k := by rw [steps,card_image_of_injOn (step_inj k x),card_range]
  simp only [one_mul,abs_le] at h1
  change _ ≤ ∑ d ∈ steps k x, P d at hh'
  simp only [P,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,h2,← mul_sum,
    mul_one] at hh'
  unfold count column
  unfold x at hh'
  rcases at_sign safe.sign (cell k j b r) with h|h <;> rw [h] at hh' ⊢ <;> linarith only [h1,hh']

end Erdos176.Center
