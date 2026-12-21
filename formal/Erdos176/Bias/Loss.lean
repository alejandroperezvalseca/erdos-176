import Erdos176.Bias.Even

/-! Charge a discarded site in proportion to the possible signs of that role. -/
namespace Erdos176.Bias
open Finset Four Stability Cycle Grid Cap Center Interior Trim Interlace
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000
open Truncation
open Distinguished

lemma omitted (hj : j ≤ t) (ht : t ≤ L) (hl : L ≤ k) (hn : S.card=h) (hg : binary G)
    (w : ZMod (k+1) → ℤ) :
    (∑ d ∈ S, discarded L t j w G d) ≤
      2*(h:ℤ)*(t+j+k-L) + 2*((t:ℤ)-j)*|∑ d ∈ S, w d| := by
  have he (i : ℕ) :
      (∑ d ∈ S, (leftCost L t i w G d + rightCost L j i w G d)) ≤
        (h:ℤ)*(Interlace.edge L t i+Interlace.edge L j i)+|∑ d ∈ S, w d| *(Interlace.edge L t i-Interlace.edge L j i) := by
    have hu : Interlace.edge L j i ≤ Interlace.edge L t i := by
      unfold Interlace.edge
      split_ifs <;> omega
    have hx : G i*(∑ d ∈ S, w d) ≤ |∑ d ∈ S, w d| := by
      rcases hg i with h|h
      · rw [h,one_mul];exact le_abs_self _
      · rw [h,neg_one_mul];exact neg_le_abs _
    unfold leftCost rightCost
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,sum_const,nsmul_eq_mul,hn]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hu)]
  have he' := sum_le_sum (s:=range k) (fun i _ => he i)
  rw [sum_add_distrib (f:=fun i => (h:ℤ)*(Interlace.edge L t i+Interlace.edge L j i)),← mul_sum,← mul_sum,
    sum_add_distrib (f:=fun i => Interlace.edge L t i),sum_sub_distrib (f:=fun i => Interlace.edge L t i),
    edges_count ht hl,edges_count (hj.trans ht) hl] at he'
  unfold discarded
  rw [sum_comm]
  linarith only [he']

lemma loss (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h) (ht : t ≤ k-1) (hj : j ≤ t) :
    (∑ d ∈ initial (model k h f), lossBoth k h t j f d) ≤
      4*((t:ℤ)+j+3)*((k:ℤ)+1)+8*((t:ℤ)-j)*tiltMass (model k h f) := by
  let u := model k h f
  have ha := model_anti hp f
  have hw := model_binary k h f
  have hn := count_initial hp hw ha
  have he0 : |∑ d ∈ initial u, translate 0 u d| = tiltMass u := by simp [translate,tiltMass]
  have he1 : |∑ d ∈ initial u, translate h u d| = tiltMass u := by
    simp only [translate,show ∀ d, u (d+h) = -u d from ha,sum_neg_distrib,abs_neg,tiltMass]
  have h0 := omitted hj (by omega : t≤k) le_rfl hn
    (show binary (maincol k f) from fun _ => safe.sign _) (translate 0 u)
  have h1 := omitted hj ht (Nat.sub_le _ _) hn (second_binary safe.sign k h) (translate h u)
  rw [he0] at h0
  rw [he1,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h1
  have hc : move 0 f=f := by ext; simp [move]
  have hf := first_fees safe hp (initial u)
  have hg := second_fees safe hk hp (initial u)
  have hp' : (k:ℤ)+1=2*h := by omega
  dsimp only [u] at *
  simp only [lossBoth,feeFor,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hn,hc]
  linarith only [h0,h1,hf,hg,hp',congrArg (fun z : ℤ => 4*((t:ℤ)+j)*z) hp']

#print axioms loss

end Erdos176.Bias
