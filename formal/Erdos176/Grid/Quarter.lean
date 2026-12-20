import Erdos176.Cycle.Mixed

/-! When the cycle length is divisible by four, compare changes at consecutive quarter turns. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma shift_sum (F : ZMod p → ℤ) (t : ZMod p) :
    (∑ i, F (i+t)) = ∑ i, F i :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (by intro; rfl)

lemma all_delta (hg : binary G) :
    2*(∑ d, delta G d) = (p:ℤ)^2-(∑ i, G i)^2 := by
  have he (i : ZMod p) : (∑ d, G (i-d)) = ∑ j, G j :=
    Fintype.sum_equiv (Equiv.subLeft i) _ _ (by intro; rfl)
  unfold delta
  rw [sum_comm]
  simp only [mul_sum,gap_id (hg _) (hg _),sum_sub_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one]
  simp_rw [← mul_sum,he,← sum_mul]
  ring

lemma gap_abs_diff {x y z : ℤ} (hx : sign x) (hy : sign y) (hz : sign z) :
    gap x y - gap x z ≤ gap z y ∧ gap y z ≤ gap x y + gap x z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> decide

lemma compare_delta (hg : binary G) (d t : ZMod p) :
    delta G (d+t)-delta G d ≤ delta G t ∧
    delta G d-delta G (d+t) ≤ delta G t ∧
    delta G t ≤ delta G d+delta G (d+t) ∧
    delta G d+delta G (d+t) ≤ 2*(p:ℤ)-delta G t := by
  have h1 (i : ZMod p) :
      gap (G i) (G (i-d-t))-gap (G i) (G (i-d)) ≤ gap (G (i-d)) (G (i-d-t)) :=
    (gap_abs_diff (hg _) (hg _) (hg _)).1
  have h2 (i : ZMod p) :
      gap (G i) (G (i-d))-gap (G i) (G (i-d-t)) ≤ gap (G (i-d)) (G (i-d-t)) := by
    rw [gap_symm (G (i-d)) (G (i-d-t))]
    exact (gap_abs_diff (hg _) (hg _) (hg _)).1
  have h3 (i : ZMod p) :
      gap (G (i-d)) (G (i-d-t)) ≤ gap (G i) (G (i-d))+gap (G i) (G (i-d-t)) :=
    (gap_abs_diff (hg _) (hg _) (hg _)).2
  have h4 (i : ZMod p) := gap_triangle (hg i) (hg (i-d)) (hg (i-d-t))
  have a := sum_le_sum (s:=univ) (fun i _ => h1 i)
  have b := sum_le_sum (s:=univ) (fun i _ => h2 i)
  have c := sum_le_sum (s:=univ) (fun i _ => h3 i)
  have e := sum_le_sum (s:=univ) (fun i _ => h4 i)
  have he := sub_shift (fun i => gap (G i) (G (i-t))) d
  simp only [sum_sub_distrib,sum_add_distrib,he,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at a b c e
  simp only [delta,← sub_sub]
  exact ⟨a,b,c,by linarith only [e]⟩

lemma quarter_difference (hg : binary G) (d t : ZMod p) (ht : t+t+(t+t)=0) :
    delta G d+delta G (d+t)-delta G (d+(t+t))-delta G (d+t+(t+t)) ≤ p := by
  have h1 := compare_delta hg d t
  have h2 := compare_delta hg (d+t) t
  have h3 := compare_delta hg (d+(t+t)) t
  have h4 := compare_delta hg (d+t+(t+t)) t
  rw [show d+t+t = d+(t+t) by ring] at h2
  rw [show d+(t+t)+t=d+t+(t+t) by ring] at h3
  rw [show d+t+(t+t)+t=d by rw [show d+t+(t+t)+t=d+(t+t+(t+t)) by ring,ht,add_zero]] at h4
  linarith only [h1.2.2.2,h2.2.1,h3.2.2.1,h4.1]


end Erdos176.Grid
