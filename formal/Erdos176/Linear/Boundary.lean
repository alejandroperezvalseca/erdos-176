import Erdos176.Linear.Doubling

/-! Every displacement is a sum of at most 4H small displacements. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k] {h : ℕ}

lemma boundary_all (hp : 2*h=k+1) (R : Finset (ZMod k)) (hm : 3≤m) (hx : k≤m*H)
    (j : ZMod k) : (m:ℤ)*distance (paint R) j ≤ 32*H*countAll R m := by
  let q := m/2
  have hq : 0<q := by unfold q;omega
  have hu : k ≤ 4*H*q := by
    rw [show 4*H*q=(4*q)*H by ring]
    exact hx.trans (Nat.mul_le_mul_right _ (by unfold q;omega))
  let a := j.val%q
  let b := j.val/q
  have ha : a<q := Nat.mod_lt _ hq
  have hb : b<4*H := (Nat.div_lt_iff_lt_mul hq).mpr ((ZMod.val_lt j).trans_le hu)
  have he : (a:ZMod k)+b*(q:ZMod k)=j := by
    rw [mul_comm (b:ZMod k),← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  have hi := boundary_small hp R (show 2*q≤m by unfold q;omega)
  have hr := boundary_small hp R (show 2*a≤m by unfold q at ha;omega)
  have ht := (distance_add (paint R) (a:ZMod k) (b*(q:ZMod k))).trans
    (add_le_add le_rfl (distance_mul (paint R) q b))
  rw [he] at ht
  have hf : (b:ℤ)+1≤4*H := by omega
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℤ) m),
    hr,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℤ) b),
    mul_le_mul_of_nonneg_right hf (countAll_pos R m)]

lemma boundary_total (hp : 2*h=k+1) (R : Finset (ZMod k)) (hm : 3≤m) (hx : k≤m*H) :
    (Rᶜ.card:ℤ)*R.card*m ≤ 16*k*H*countAll R m := by
  have he := sum_le_sum (s:=univ) fun j _ => boundary_all hp R hm hx j
  rw [← mul_sum,boundary,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at he
  linarith only [he]

end Erdos176.Linear
