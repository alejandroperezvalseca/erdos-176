import Erdos176.Linear.Distance

/-! Compare the two colourings through the bijection y ↦ 2y−z. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable [NeZero k] {h : ℕ}

lemma double_sum_perm (hp : 2*h=k+1) (F : ZMod k → ℤ) (z : ZMod k) :
    (∑ y, F (2*y-z)) = ∑ y, F y := by
  have hh : (2:ZMod k)*h=1 := by
    rw [← Nat.cast_two,← Nat.cast_mul,hp,Nat.cast_succ,ZMod.natCast_self,zero_add]
  let e : ZMod k ≃ ZMod k :=
    { toFun := fun y => 2*y-z
      invFun := fun y => h*(y+z)
      left_inv := fun y => by
        change (h:ZMod k)*(2*y-z+z)=y
        rw [sub_add_cancel,← mul_assoc,mul_comm (h:ZMod k) 2,hh,one_mul]
      right_inv := fun y => by
        change 2*((h:ZMod k)*(y+z))-z=y
        rw [← mul_assoc,hh,one_mul,add_sub_cancel_right] }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

def countAt (R : Finset (ZMod k)) (z : ℕ) := ∑ y, crossing R y (2*y-z)
def countAll (R : Finset (ZMod k)) (m : ℕ) := ∑ z ∈ range m, countAt R z

lemma countAt_pos (R : Finset (ZMod k)) (z : ℕ) : 0 ≤ countAt R z := by
  unfold countAt
  exact sum_nonneg fun _ _ => crossing_nonneg _ _ _

lemma countAll_pos (R : Finset (ZMod k)) (m : ℕ) : 0 ≤ countAll R m := by
  unfold countAll
  exact sum_nonneg fun _ _ => countAt_pos _ _

lemma count_gap (hp : 2*h=k+1) (R : Finset (ZMod k)) (z : ℕ) :
    (∑ y, gap (paint R y) (paint R (2*y-z))) = 2*countAt R z := by
  simp only [painted,sum_sub_distrib,sum_add_distrib,← mul_sum,
    double_sum_perm hp (paint R) z,countAt,add_sub_cancel_right]

lemma boundary_shift (hp : 2*h=k+1) (R : Finset (ZMod k)) (z j : ℕ) :
    distance (paint R) j ≤ 2*countAt R z+2*countAt R (z+j) := by
  rw [← count_gap hp,← count_gap hp,distance,← sum_add_distrib,
    ← double_sum_perm hp (fun y => gap (paint R y) (paint R (y-j))) z]
  refine sum_le_sum fun y _ => ?_
  rw [Nat.cast_add,← sub_sub,gap_symm (paint R y) (paint R (2*y-z))]
  exact walk _ _ _

lemma boundary_small (hp : 2*h=k+1) (R : Finset (ZMod k)) (hj : 2*j≤m) :
    (m:ℤ)*distance (paint R) j ≤ 8*countAll R m := by
  have he := sum_le_sum (s:=range (m-j)) fun z _ => boundary_shift hp R z j
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : j≤m),
    sum_add_distrib,← mul_sum,← mul_sum] at he
  have h0 : (∑ z ∈ range (m-j), countAt R z) ≤ countAll R m :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun _ _ _ => countAt_pos _ _
  have h1 : (∑ z ∈ range (m-j), countAt R (z+j)) ≤ countAll R m :=
    image_bound _ (range m) (fun z => z+j) (countAt R) (countAt_pos R)
      (fun _ _ _ _ hh => Nat.add_right_cancel hh)
      (fun z hz _ => mem_range.mpr (by change z+j<m;rw [mem_range] at hz;omega))
  have hs : (m:ℤ) ≤ 2*((m:ℤ)-j) := by omega
  linarith only [he,h0,h1,mul_le_mul_of_nonneg_right hs (distance_pos (paint R) j)]

end Erdos176.Linear
