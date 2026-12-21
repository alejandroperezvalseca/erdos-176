import Erdos176.Interlace.Account
import Erdos176.Interlace.Band

/-! For each displacement the two observations charge its column and the doubled column. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def feeFor (L a t r : ℕ) (f : ℕ → ℤ) (w G : ZMod (k+1) → ℤ) (d : ZMod (k+1)) :=
  totalFee k L (move a f) d + 2*discarded L t r (translate a w) G d + 4

lemma fee_pos (hw : binary w) (hg : binary G) (f : ℕ → ℤ)
    (L a t r : ℕ) (d : ZMod (k+1)) : 0 ≤ feeFor L a t r f w G d := by
  have hh : 0 ≤ discarded L t r (translate a w) G d :=
    sum_nonneg fun _ _ => add_nonneg (left_ge (translate_binary hw a) hg ..)
      (right_ge (translate_binary hw a) hg ..)
  unfold feeFor
  have := fee_ge (move a f) L d
  omega

lemma one_role (hk : 5 ≤ k) (ha : a ≤ k) (h j : ℕ) (f : ℕ → ℤ)
    (d : ZMod (k+1)) (b : ℕ) (l : ZMod (k+1) → Bool) (hb : ∀ z, valid (l z) b) :
    (∑ i ∈ range k, ∑ v ∈ range k, role k (translate a (model k h f))
      (move a (mask k j (model k h f) f)) {d} b l i v) ≤
      errors k h j f (mult (k+1) b d + a) := by
  have hi : Set.InjOn (mult (k+1) b) (↑({d} : Finset (ZMod (k+1)))) := by
    intro x hx y hy _
    simp only [mem_coe,mem_singleton] at hx hy
    exact hx.trans hy.symm
  have hh := role_limit (translate a (model k h f)) (move a (mask k j (model k h f) f))
    {d} b l hk hb hi
  rw [image_singleton,one_column] at hh
  exact hh.trans (miss_translate _ _ _ _ ha)

lemma initial_charge (safe : Safe (k^2) k f) (hf : Fits k a L) (hk : 5 ≤ k) (ha : a ≤ k)
    (hg : binary G) (hm : agrees L (move a f) G) (ht : 3 ≤ t) (ht' : j+1 ≤ t) (hr : j ≤ r)
    (hd : d ∈ initial (translate a (model k h f))) :
    2*delta G d ≤ 4*(errors k h j f (d+a) + errors k h j f (step2 d+a)) +
      feeFor L a t r f (model k h f) G d := by
  let w := model k h f
  let u := translate a w
  let g := move a (mask k j w f)
  have he (i v : ℕ) (hi : active k i v) (hu : i+t<L) (hv : v<L)
      (h1 : edge L t i=0) (h2 : edge L r v=0)
      (hs : ap k (Cycle.path k (move a f) i v) 2 1 = u (Grid.diff k i v)) (hx : Grid.diff k i v=d) :
      1 ≤ firstCostAt k u g d i v := by
    have aux := observed hf w u f d hk h1 h2 hr ht'
    unfold g firstCostAt
    rw [aux 1 _ (by intro;simp [valid]) (by intros;omega),
      aux 2 _ (by intro;simp [valid]) (by simp)]
    exact first_hit safe hf hk hi hv (by omega) hs hd hx
  have hh := account (translate_binary (model_binary k h f) a) hg hm ht hf.small
    (firstCostAt k u g d) (first_cost_ge _ _ _) he
  have h1 := one_role hk ha h j f d 1 (fun _ => true) (by intro;simp [valid])
  have h2 := one_role hk ha h j f d 2 (fun _ => false) (by intro;simp [valid])
  rw [times_one,id_eq] at h1
  rw [times_two] at h2
  simp only [firstCostAt,sum_add_distrib] at hh
  unfold feeFor
  dsimp only [g,u,w] at hh
  linarith only [hh,h1,h2]

end Erdos176.Interlace
