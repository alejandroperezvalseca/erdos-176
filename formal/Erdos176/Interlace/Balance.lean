import Erdos176.Interlace.Margin

/-! For even h the prescribed signs on the initial shifts are balanced. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma balanced_signs (hp : k+1=2*h) (hh : h%2=0) (hw : binary w) (ha : anti w h) :
    ∑ d ∈ initial w, w d = 0 := by
  let u := ((h/2:ℕ):ZMod (k+1))
  have hu : u+u=(h:ZMod (k+1)) := by
    unfold u
    rw [← Nat.cast_add,show h/2+h/2=h by omega]
  have hs (d : ZMod (k+1)) (hd : d ∈ doubles w) : d+h ∈ doubles w := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    have hx := in_doubles hp hw ha (x+u)
    unfold step2 at hx ⊢
    rwa [add_add_add_comm,hu] at hx
  have he : (∑ d ∈ doubles w, w d) = ∑ d ∈ doubles w, -w d := by
    refine sum_bij (fun d _ => d+h) hs ?_ ?_ ?_
    · intro a _ b _ hx
      exact add_right_cancel hx
    · intro b hb
      exact ⟨b+h,hs b hb,by dsimp only; rw [add_assoc,double_h h hp,add_zero]⟩
    · intro d _
      simp only [ha d,neg_neg]
  have hx : (∑ d ∈ initial w, w d) = -∑ d ∈ doubles w, w d := by
    rw [doubles,sum_image (inj_initial hp hw ha),← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    have hn : w d ≠ w (step2 d) := (mem_filter.mp hd).2
    rcases hw d with hv|hv <;> rcases hw (step2 d) with hu|hu <;> omega
  rw [sum_neg_distrib] at he
  omega

lemma sum_discarded (hw : ∑ d ∈ S, w d = 0) (hn : S.card=h) (G : ZMod (k+1) → ℤ)
    (ht : t ≤ L) (hj : j ≤ L) (hl : L ≤ k) :
    (∑ d ∈ S, discarded L t j w G d) = 2*(h:ℤ)*(t+j+k-L) := by
  have he (i : ℕ) :
      (∑ d ∈ S, (leftCost L t i w G d + rightCost L j i w G d)) =
        (h:ℤ)*(edge L t i+edge L j i) := by
    unfold leftCost rightCost
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,hw,sum_const,nsmul_eq_mul,hn]
    ring
  unfold discarded
  rw [sum_comm]
  simp_rw [he]
  rw [← mul_sum,sum_add_distrib,edges_count ht hl,edges_count hj hl]
  ring

end Erdos176.Interlace
