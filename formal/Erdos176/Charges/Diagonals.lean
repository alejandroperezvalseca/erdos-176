import Erdos176.Charges.Sector

/-! Costs of the two observations on the original and the translated grid. -/
namespace Erdos176.Charges
open Finset Four Cycle Center Smooth
open Stability (budget)
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000
open Grid Cap Interior Trim Interlace Distinguished Layers

def Accounts (k h j : ℕ) (f : ℕ → ℤ) (G : ZMod (k+1) → ℤ) :=
  amount G (initial (model k h f)) ≤ load k h j f+(2*(buffer j:ℤ)+4)*((k:ℤ)+1) ∧
  amount G (oddFail (model k h f)) ≤ 2*load k h j f+(2*(j:ℤ)+10)*((k:ℤ)+1)

lemma both_accounts (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (hh : h%2=1)
    (hj : 4*(2*j+2) ≤ k+1) (hc : Nat.Coprime 3 (k+1)) :
    Accounts k h j f (maincol k f) ∧ Accounts k h j f (second k h f) := by
  let u := model k h f
  have hw : binary u := model_binary k h f
  have ha : anti u h := model_anti hp f
  have hs : separate (doubles u) h := by
    unfold doubles
    rw [← times_two]
    exact even_sep hp hh _ 2 (Or.inl rfl)
  have he := available safe (by omega) hp (by omega : 2*j<k) hs
  have hi := available safe (by omega) hp (by omega : 2*j<k) (initial_sep hp hw ha)
  have hf := oddFail_sep hp hw ha hh
  have hn := Diagonal.at_most_half hp hf
  have ht := four safe (by omega) hp hh (by omega : 2*j<k) hc hf
  constructor
  · constructor
    · have h := raw_cost safe hk hp (show j+3 ≤ k by omega)
      rw [show Trim.width j=(buffer j:ℤ) by unfold buffer Trim.width;push_cast;rfl] at h
      dsimp only [u] at he hi
      linarith only [h,he.1,hi.1,Nat.cast_nonneg (α:=ℤ) k]
    have hc' := sum_le_sum (s:=oddFail u) (fun d hd => Diagonal.one_shift safe hk
      (by omega : j+3 ≤ k) hd)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hc'
    have hu := mul_le_mul_of_nonneg_right (show 2*((oddFail u).card:ℤ) ≤ k+1 by omega)
      (show 0 ≤ 4*(j:ℤ)+14 by positivity)
    have hz := tolls_total safe (by omega) (oddFail u)
    unfold amount
    dsimp only [u] at hc' ht hu hz
    linarith only [ht.1,hc',hu,hz,Nat.cast_nonneg (α:=ℤ) k]
  constructor
  · have hc' := sum_le_sum (s:=initial u) fun d hd =>
      initial1 safe hk hp (by unfold buffer;omega : j ≤ buffer j) hd
    have hz := plain_second safe (by omega) hp (by unfold buffer;omega : buffer j ≤ k-1) u
      (second k h f) (count_initial hp hw ha).le
    simp only [sum_add_distrib,← mul_sum] at hc'
    rw [doubles,sum_image (inj_initial hp hw ha),sum_image (inj_initial hp hw ha)] at he
    unfold amount
    dsimp only [u] at hc' hz he hi
    linarith only [he.2,hi.2,hc',hz]
  have hc' := sum_le_sum (s:=oddFail u) (fun d hd => all_charge safe hk hp j hd)
  simp only [sum_add_distrib,← mul_sum] at hc'
  have hz := plain_second safe (by omega) hp (by omega : j+3 ≤ k-1) u (second k h f) hn
  rw [Nat.cast_add,Nat.cast_ofNat] at hz
  unfold amount
  dsimp only [u] at hc' hz ht
  linarith only [ht.2,hc',hz]

#print axioms both_accounts

end Erdos176.Charges
