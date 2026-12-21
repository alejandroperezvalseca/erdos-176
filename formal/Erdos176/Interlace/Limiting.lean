import Erdos176.Interlace.ReadCost
import Erdos176.Interlace.Balance

/-! Sum the end losses over half the cycle or over the balanced initial shifts. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma plain_first (safe : Safe (k^2) k f) (hp : k+1=2*h) (ht : t ≤ k)
    (w G : ZMod (k+1) → ℤ) (hn : S.card ≤ h) :
    (∑ d ∈ S, feeFor k 0 t t f w G d) ≤ 2*(2*(t:ℤ)+2)*((k:ℤ)+1) := by
  have he := first_fees safe hp S
  have hx : move 0 f=f := by ext; simp [move]
  simp only [feeFor,hx,same_margin _ _ _ ht le_rfl,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hu := mul_le_mul_of_nonneg_right (show 2*(S.card:ℤ) ≤ k+1 by omega)
    (show (0:ℤ) ≤ 4*t+2 by positivity)
  linarith only [he,hu]

lemma plain_second (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (ht : t ≤ k-1) (w G : ZMod (k+1) → ℤ) (hn : S.card ≤ h) :
    (∑ d ∈ S, feeFor (k-1) h t t f w G d) ≤ 2*(2*(t:ℤ)+4)*((k:ℤ)+1) := by
  have he := second_fees safe hk hp S
  simp only [feeFor,same_margin _ _ _ ht (Nat.sub_le _ _),sum_add_distrib,sum_const,
    nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  have hu := mul_le_mul_of_nonneg_right (show 2*(S.card:ℤ) ≤ k+1 by omega)
    (show (0:ℤ) ≤ 4*t+4 by positivity)
  linarith only [he,hu]

def lossBoth (k h t r : ℕ) (f : ℕ → ℤ) (d : ZMod (k+1)) :=
  feeFor k 0 t r f (model k h f) (maincol k f) d +
  feeFor (k-1) h t r f (model k h f) (second k h f) d

lemma loss_pos (hf : Period.Signs f) (h t r : ℕ) (d : ZMod (k+1)) :
    0 ≤ lossBoth k h t r f d :=
  add_nonneg (fee_pos (model_binary k h f) (fun _ => hf _) ..)
    (fee_pos (model_binary k h f) (second_binary hf k h) ..)

lemma plain (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (ht : t ≤ k-1) :
    (∑ d ∈ initial (model k h f), lossBoth k h t t f d) ≤ 4*(2*(t:ℤ)+3)*((k:ℤ)+1) := by
  have hn := (count_initial hp (model_binary k h f) (model_anti hp f)).le
  simp only [lossBoth,sum_add_distrib]
  linarith only [plain_first safe hp (by omega : t ≤ k) (model k h f) (maincol k f) hn,
    plain_second safe hk hp ht (model k h f) (second k h f) hn]

lemma balanced (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (hh : h%2=0)
    (ht : t ≤ k-1) (hj : j ≤ k-1) :
    (∑ d ∈ initial (model k h f), lossBoth k h t j f d) ≤ 4*((t:ℤ)+j+3)*((k:ℤ)+1) := by
  let u := model k h f
  have ha := model_anti hp f
  have hw := model_binary k h f
  have hn := count_initial hp hw ha
  have he := balanced_signs hp hh hw ha
  have he0 : (∑ d ∈ initial u, translate 0 u d) = 0 := by simpa [translate] using he
  have he1 : (∑ d ∈ initial u, translate h u d) = 0 := by
    simp only [translate,show ∀ d, u (d+h) = -u d from ha,sum_neg_distrib,show ∑ d ∈ initial u, u d=0 from he,neg_zero]
  have h0 := sum_discarded he0 hn (maincol k f) (by omega : t ≤ k) (by omega : j ≤ k) le_rfl
  have h1 := sum_discarded he1 hn (second k h f) ht hj (Nat.sub_le _ _)
  have hc : move 0 f=f := by ext; simp [move]
  have hf := first_fees safe hp (initial u)
  have hg := second_fees safe hk hp (initial u)
  have hp' : (k:ℤ)+1=2*h := by omega
  dsimp only [u] at *
  simp only [lossBoth,feeFor,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hn,hc]
  rw [h0,h1,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  linarith only [hf,hg,hp',congrArg (fun z : ℤ => 4*((t:ℤ)+j)*z) hp']

end Erdos176.Interlace
