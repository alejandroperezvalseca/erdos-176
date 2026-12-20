import Erdos176.Cap.Price

/-! The truncated costs on any one representative from each half-period pair account for about half of the total. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma near_prices (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) (d : ZMod (k+1)) :
    unitCost k w f d ≤ unitCost k w f (d+(h:ZMod (k+1))) + 8 := by
  have he (i : ℕ) (hi : i<h) :
      |unitCost k w f i - unitCost k w f ((h+i:ℕ):ZMod (k+1))| ≤ 8 := by
    have hh := abs_le.mp (within_two safe hk hp hw ha i hi)
    rw [unitCost,unitCost,val_cast _ (by omega),val_cast _ (by omega),abs_le]
    omega
  by_cases hd : d.val<h
  · have hh := abs_le.mp (he d.val hd)
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm (h:ZMod (k+1))] at hh
    omega
  · have hx : d.val<k+1 := ZMod.val_lt d
    have hh := abs_le.mp (he (d.val-h) (by omega))
    rw [Nat.add_sub_of_le (by omega : h≤d.val),ZMod.natCast_zmod_val] at hh
    have eq : d+(h:ZMod (k+1)) = ((d.val-h:ℕ):ZMod (k+1)) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val]
      apply eq_sub_iff_add_eq.mpr
      rw [add_assoc,double_h h hp,add_zero]
    rw [eq]
    omega

lemma subset_bill (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hw : binary w) (ha : anti w h) {S : Finset (ZMod (k+1))} (hs : separate S h)
    (hn : S.card=h) :
    2*(∑ d ∈ S, unitCost k w f d) ≤ bill k w f + 4*((k:ℤ)+1) := by
  have H := sum_le_sum (s:=S) (fun d _ => near_prices safe hk hp hw ha d)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hn] at H
  rw [bill,← half_split hp hs hn]
  omega

lemma cost_both (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) :
    2*(∑ d ∈ initial w, (unitCost k w f d + unitCost k w f (step2 d))) ≤
      3*bill k w f+4*((k:ℤ)+1) := by
  have hi := subset_bill safe hk hp hw ha (initial_sep hp hw ha) (count_initial hp hw ha)
  have he : (∑ d ∈ doubles w, unitCost k w f d) ≤ bill k w f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => price_pos _ _ _ _)
  rw [doubles,sum_image (inj_initial hp hw ha)] at he
  rw [sum_add_distrib]
  linarith only [hi,he]

lemma cost_one (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=1) :
    (∑ d ∈ initial w, (unitCost k w f d + unitCost k w f (step2 d))) ≤
      bill k w f+4*((k:ℤ)+1) := by
  have hi := subset_bill safe hk hp hw ha (initial_sep hp hw ha) (count_initial hp hw ha)
  have hd : separate (doubles w) h := by
    unfold doubles
    rw [← times_two]
    exact even_sep hp hh _ 2 (Or.inl rfl)
  have he := subset_bill safe hk hp hw ha hd (count_doubles hp hw ha)
  rw [doubles,sum_image (inj_initial hp hw ha)] at he
  rw [sum_add_distrib]
  linarith only [hi,he]


end Erdos176.Cap
