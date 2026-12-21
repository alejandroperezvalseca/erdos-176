import Erdos176.Linear.Many

/-! A transition of the two kinds of residue forces equal signs in the word, up to six errors. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {h c y z : ℕ}

def pivot (k y c : ℕ) := y+(c+1)*k

lemma pivot_fits (hk : 7≤k) (hp : 2*h=k+1) (hy : y<k) (hc : c<h-3) (hd : d<h) :
    d≤pivot k y c ∧ pivot k y c+(k+1)*d < size k := by
  have ha := Nat.mul_le_mul_right k (show c+1+d+2≤k-1 by omega)
  rw [add_mul (c+1+d) 2 k,add_mul (c+1) d k] at ha
  have hb := Nat.le_mul_of_pos_left k (by omega : 0<c+1)
  unfold pivot size
  rw [Nat.succ_mul k d,mul_comm k d]
  omega

lemma z_identity (hk : 1≤k) (f : ℕ → ℤ) (hd : 0<d) (hz : d≤z)
    (hu : z+(k+1)*d < size k) :
    Z k f (z-d) d - Z k f (z+d) d =
      f (z-d) - f (z+(k+1)*d) + f z - f (z+k*d) := by
  have hv := hu
  rw [Nat.succ_mul] at hv
  have hi := shift_point hk d
  have he := (endpoint hk f hd (by omega : z-d+k*d<size k)).1
  have ht := (endpoint hk f hd (by omega : z+d+k*d<size k)).2
  rw [Nat.sub_add_cancel hz,S,if_pos (show 0<d ∧ z+(k-1)*d<size k by omega)] at he
  rw [S,if_pos (show 0<d ∧ z+d+(k-1)*d<size k by omega),
    show z+d+k*d=z+(k+1)*d by rw [Nat.succ_mul];omega] at ht
  linarith only [he,ht,Period.step_move k z d f]

lemma local_gap {a b c d X Y U L T : ℤ}
    (hX : sign X) (hY : sign Y) (hU : sign U)
    (ha : sign a) (hb : sign b) (hc : sign c) (hd : sign d)
    (he : L-T=a-b+c-d) :
    gap Y X ≤ |L|+|T|+gap a X+gap b Y+gap c U+gap d U := by
  have h1 := abs_le.mp (gap_abs ha hX).le
  have h2 := abs_le.mp (gap_abs hb hY).le
  have h3 := abs_le.mp (gap_abs hc hU).le
  have h4 := abs_le.mp (gap_abs hd hU).le
  have h5 := gap_abs hY hX
  have h6 := abs_le.mp (le_refl |L|)
  have h7 := abs_le.mp (le_refl |T|)
  rw [abs_eq_max_neg] at h5
  omega

def mistake (f F : ℕ → ℤ) (x : ℕ) := gap (f x) (F x)

lemma compare (R : Finset (ZMod k)) {σ : ZMod k → ℤ} {w : ZMod (k+1) → ℤ}
    (hk : 1≤k) (hf : Period.Signs f) (hs : binary σ) (hw : binary w)
    (hd : 0<d) (hz : d≤z) (hu : z+(k+1)*d < size k) (hr : switchAt R z d) :
    gap (w z) (w ((z:ZMod (k+1))-d)) ≤
      toll R f (z-d) d + toll R f (z+d) d +
      mistake f (predict R σ w) (z-d) + mistake f (predict R σ w) (z+(k+1)*d) +
      mistake f (predict R σ w) z + mistake f (predict R σ w) (z+k*d) := by
  have he : ((z-d:ℕ):ZMod k) ∈ R := by rw [Nat.cast_sub hz];exact hr.2.1
  have ht : ((z+d:ℕ):ZMod k) ∈ R := by rw [Nat.cast_add];exact hr.2.2
  rw [toll,if_pos he,toll,if_pos ht]
  simp only [mistake,predict,if_neg hr.1,mul_comm k d,
    mul_comm (k+1) d,cast_col,cast_plus,if_pos hr.2.2,Nat.cast_sub hz,if_pos hr.2.1]
  have hi := z_identity hk f hd hz hu
  rw [mul_comm k d,mul_comm (k+1) d] at hi
  exact local_gap (hw _) (hw _) (hs _) (hf _) (hf _) (hf _) (hf _) hi

end Erdos176.Linear
