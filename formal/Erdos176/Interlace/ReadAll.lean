import Erdos176.Interlace.ReadCost

/-! The shifted four observations with the mask on the original strip. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

def paidFour (k h j : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  errors k h j f (d+h) + errors k h j f (mult (k+1) 2 d+h) +
  errors k h j f (mult (k+1) 3 d+h) + errors k h j f (mult (k+1) 4 d+h)

lemma shifted_agrees (k h : ℕ) (f : ℕ → ℤ) :
    agrees (k-1) (move h f) (second k h f) := fun _ hi => on_grid hi

lemma all_charge (safe : Safe (k^2) k f) (hk : 5 ≤ k) (hp : k+1=2*h) (j : ℕ)
    (hd : d ∈ oddFail (model k h f)) :
    2*delta (second k h f) d ≤ 4*paidFour k h j f d +
      feeFor (k-1) h (j+3) (j+3) f (model k h f) (second k h f) d := by
  let w := model k h f
  let u := translate h w
  let g := move h (mask k j w f)
  have ha : h ≤ k := by omega
  have hf := half_fits (by omega : 2 ≤ k) hp
  have hd' : d ∈ oddFail u := by rw [show oddFail u = oddFail w from failing_translate (model_anti hp f)];exact hd
  have he (i v : ℕ) (hi : active k i v) (hu : i+(j+3)<k-1) (hv : v<k-1)
      (h1 : edge (k-1) (j+3) i=0) (h2 : edge (k-1) (j+3) v=0)
      (hs : ap k (Cycle.path k (move h f) i v) 2 1 = u (Grid.diff k i v)) (hx : Grid.diff k i v=d) :
      1 ≤ sharedCost k u g {d} i v := by
    have aux := observed hf w u f d hk h1 h2 (by omega : j ≤ j+3) (by omega)
    unfold g sharedCost
    rw [aux 1 _ (by intro;simp [valid]) (by intros;omega),
      aux 2 _ (by intro;simp [valid]) (by intros;omega),
      aux 3 _ (by intro;unfold valid;omega) (by intros;omega),
      aux 4 _ (by intro;simp [valid]) (by simp)]
    exact both_hits safe hf hk hi hv (by omega) hs hd' hx
  have hh := account (translate_binary (model_binary k h f) h) (second_binary safe.sign k h)
    (shifted_agrees k h f) (by omega : 3 ≤ j+3) hf.small
    (sharedCost k u g {d}) (Diagonal.shared_nonneg _ _ _) he
  have h1 := one_role hk ha h j f d 1 (fun _ => true) (by intro;simp [valid])
  have h2 := one_role hk ha h j f d 2 (atTwo u) (by intro;simp [valid])
  have h3 := one_role hk ha h j f d 3 (atThree u) (by intro;unfold valid;omega)
  have h4 := one_role hk ha h j f d 4 (fun _ => false) (by intro;simp [valid])
  rw [times_one,id_eq] at h1
  simp only [sharedCost,sum_add_distrib] at hh
  unfold feeFor paidFour
  dsimp only [g,u,w] at hh h2 h3
  linarith only [hh,h1,h2,h3,h4]

end Erdos176.Interlace
