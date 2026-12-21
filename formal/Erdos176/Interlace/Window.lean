import Erdos176.Interlace.Words

/-! Every shifted path in the smaller square has its first two windows available. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

structure Fits (k a L : ℕ) : Prop where
  positive : 0 < L
  small : L ≤ k
  bound : a+(L-1)*(k+1)<k^2

lemma zero_fits (hk : 1 ≤ k) : Fits k 0 k :=
  ⟨hk,le_rfl,by have := width_square hk;omega⟩

lemma half_fits (hk : 2 ≤ k) (hp : k+1=2*h) : Fits k h (k-1) := by
  refine ⟨by omega,by omega,?_⟩
  have he := width_square (k:=k) (by omega)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ k-1),Nat.add_mul,one_mul] at he
  omega

def inside (k a : ℕ) (u : ℤ) := 0 ≤ u ∧ (a:ℤ)+u<(k:ℤ)^2

lemma inside_of_le (hf : Fits k a L) {x : ℤ}
    (hx : 0 ≤ x) (hu : x ≤ ((L:ℤ)-1)*(k+1)) : inside k a x := by
  have he : (a:ℤ)+((L:ℤ)-1)*(k+1)<(k:ℤ)^2 := by
    have hh := hf.bound
    have hm : (a:ℤ)+((L-1:ℕ):ℤ)*(k+1)<(k:ℤ)^2 := by exact_mod_cast hh
    rwa [Nat.cast_sub hf.positive,Nat.cast_one] at hm
  exact ⟨hx,by omega⟩

lemma middle_position (hf : Fits k a L) (hi : i<L) (hv : v<L) (ht : t≤k+1) :
    inside k a (pos k i v t) := by
  have h1 : (0:ℤ) ≤ k+1-t := by omega
  have h2 : (0:ℤ) ≤ L-1-i := by omega
  have h3 : (0:ℤ) ≤ L-1-v := by omega
  have h4 : (0:ℤ) ≤ t := Nat.cast_nonneg _
  apply inside_of_le hf
  · unfold pos
    linarith only [mul_nonneg h1 (Nat.cast_nonneg (α:=ℤ) v),
      mul_nonneg h4 (Nat.cast_nonneg (α:=ℤ) i)]
  · unfold pos
    linarith only [mul_nonneg h1 h3,mul_nonneg h4 h2]

lemma last_position (hf : Fits k a L) (hi : t ≤ i) (hu : i+t<L) (hv : v<L) :
    inside k a (pos k i v (k+1+t)) := by
  have hs := hf.small
  have h1 : (0:ℤ) ≤ i-t := by omega
  have h2 : (0:ℤ) ≤ L-1-i-t := by omega
  have h3 : (0:ℤ) ≤ k+1-v+i := by omega
  have h4 : (0:ℤ) ≤ k+1-i+v := by omega
  have h5 : (0:ℤ) ≤ k+1 := by omega
  have h6 : (0:ℤ) ≤ t := Nat.cast_nonneg _
  apply inside_of_le hf <;> unfold pos <;> push_cast
  · linarith only [mul_nonneg h1 h5,mul_nonneg h6 h3]
  · linarith only [mul_nonneg h2 h5,mul_nonneg h6 h4]

lemma shifted_ap (safe : Safe (k^2) k f) (hn : i≠v)
    (h1 : inside k a (pos k i v t)) (h2 : inside k a (pos k i v (t+(k-1)))) :
    |ap k (Cycle.path k (move a f) i v) t 1| ≤ 1 := by
  have he (r : ℕ) : pos k i v (t+r) = pos k i v t+(r:ℤ)*(i-v:ℤ) := by
    unfold pos
    rw [Nat.cast_add]; ring
  rw [he] at h2
  obtain ⟨h0,h1⟩ := h1
  obtain ⟨h0',h2⟩ := h2
  refine le_trans (le_of_eq ?_) (signed_small safe (a+pos k i v t) ((i:ℤ)-v) (by omega)
    (by omega) h1 (by omega) (by omega))
  congr 1
  unfold ap
  apply sum_congr rfl
  intro r hr
  have h3 : 0 ≤ pos k i v t+(r:ℤ)*(i-v:ℤ) := by
    rcases le_total (i:ℤ) v with h|h
    · have h4 := mem_range.mp hr
      have hh := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ ((k-1:ℕ):ℤ)-r by omega) (show (i:ℤ)-v ≤ 0 by omega)
      linarith only [hh,h0']
    exact add_nonneg h0 (mul_nonneg (by positivity) (by omega))
  rw [Cycle.path,mul_one,he,move]
  congr 1
  omega

lemma second_window (safe : Safe (k^2) k f) (hf : Fits k a L)
    (hi : i<L) (hv : v<L) (hn : i≠v) :
    |ap k (Cycle.path k (move a f) i v) 2 1| ≤ 1 := by
  have := hf.positive
  have := hf.small
  apply shifted_ap safe hn (middle_position hf hi hv (by omega))
  exact middle_position hf hi hv (by omega)

end Erdos176.Interlace
