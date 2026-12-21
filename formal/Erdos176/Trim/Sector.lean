import Erdos176.Trim.Cost

/-! A charge to at most one column from each pair can be paid in full
by the two variances. There is no additive error for the strip boundary. -/
namespace Erdos176.Trim
open Finset Four Stability Cycle Grid Cap Center Interior
variable {k h i j v : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
set_option maxHeartbeats 850000

def errors (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  misses k (model k h f) (mask k j (model k h f) f) d.val

lemma pair_aux (p a x y : ℤ) (ha : 4*a ≤ p) (hx : 2*x ≤ p) (hy : 2*y ≤ p)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hn : x ≤ y+a) :
    (p-2*a)*x ≤ x*(p-a-x)+y*(p-a-y) := by
  rcases le_total x a with h|h
  · linarith only [mul_nonneg hx' (show 0 ≤ a-x by omega),
      mul_nonneg hy' (show 0 ≤ p-a-y by omega)]
  linarith only [mul_nonneg (show 0 ≤ y-x+a by omega) (show 0 ≤ p-x-y by omega),
    mul_nonneg (show 0 ≤ x-a by omega) (show 0 ≤ p-2*x by omega)]

lemma neighbors (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 2*j < k) (d : ZMod (k+1)) :
    errors k h j f d ≤ errors k h j f (d+(h:ZMod (k+1))) + (2*j+2) := by
  let u := model k h f
  let x (d : ZMod (k+1)) := misses k u f d.val
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have he (i : ℕ) (hi : i<h) :
      |x i - x ((h+i:ℕ):ZMod (k+1))| ≤ 2 := by
    unfold x
    rw [val_cast _ (by omega),val_cast _ (by omega)]
    exact within_two safe hk hp hw ha i hi
  have hh : x d ≤ x (d+(h:ZMod (k+1))) + 2 := by
    by_cases hd : d.val<h
    · have h1 := abs_le.mp (he d.val hd)
      rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm (h:ZMod (k+1))] at h1
      omega
    · have hx : d.val<k+1 := ZMod.val_lt d
      have h1 := abs_le.mp (he (d.val-h) (by omega))
      rw [Nat.add_sub_of_le (by omega : h≤d.val),ZMod.natCast_zmod_val] at h1
      have eq : d+(h:ZMod (k+1)) = ((d.val-h:ℕ):ZMod (k+1)) := by
        rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val]
        apply eq_sub_iff_add_eq.mpr
        rw [add_assoc,double_h h hp,add_zero]
      rw [eq]
      omega
  have h1 : errors k h j f d ≤ x d := fewer _ _ _ _ _
  have h2 := fewer_lower hw safe.sign hj (ZMod.val_lt (d+(h:ZMod (k+1))))
  unfold x at hh h1
  unfold errors at h1 ⊢
  dsimp only [u] at *
  omega

lemma values (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 2*j < k) (d : ZMod (k+1)) :
    2*errors k h j f d ≤ (k:ℤ)+1 ∧
    mass k j f d = 4*errors k h j f d*((k:ℤ)+1-(2*j+2)-errors k h j f d) := by
  let u := model k h f
  have hd := ZMod.val_lt d
  constructor
  · have hl : errors k h j f d ≤ misses k u f d.val := fewer _ _ _ _ _
    have ht : 2*misses k u f d.val ≤ (k:ℤ)+1 := by
      by_cases h : d.val<h
      · exact (nearest_half safe hk hp d.val h).1
      have hh := (nearest_half safe hk hp (d.val-((k+1)/2)) (by omega)).2
      rwa [show _+(d.val-((k+1)/2))=d.val by omega] at hh
    omega
  · have hw : binary u := model_binary k h f
    have he : 2*errors k h j f d = (height k j:ℤ)-u d.val*column k j f d.val :=
      misses_in hw safe.sign hj hd
    have he' := congrArg (fun x : ℤ => ((height k j:ℤ)-x)^2) he
    rw [height_int hj] at he'
    rw [mass,spread,height_int hj]
    rcases hw d.val with hb|hb <;> rw [hb] at he' <;> linarith only [he']

lemma one_pair (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (d : ZMod (k+1)) :
    4*((k:ℤ)-4*j-3)*errors k h j f d ≤ mass k j f d + mass k j f (d+(h:ZMod (k+1))) := by
  have hx := values safe hk hp (show 2*j < k by omega) d
  have hy := values safe hk hp (show 2*j < k by omega) (d+(h:ZMod (k+1)))
  have ht := pair_aux ((k:ℤ)+1) (2*j+2) _ _ (by omega) hx.1 hy.1
    (misses_nonneg _ _ _) (misses_nonneg _ _ _) (neighbors safe hk hp (by omega) d)
  linarith only [hx.2,hy.2,ht]

lemma sector (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) {S : Finset (ZMod (k+1))} (hs : separate S h) (hn : S.card=h) :
    4*((k:ℤ)-4*j-3)*(∑ d ∈ S, errors k h j f d) ≤ variance k j f := by
  have ht := sum_le_sum (s:=S) (fun d _ => one_pair safe hk hp hj d)
  rw [← mul_sum,sum_add_distrib,half_split hp hs hn,mass_total] at ht
  exact ht

end Erdos176.Trim
