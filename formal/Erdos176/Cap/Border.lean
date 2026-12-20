import Erdos176.Cap.Mass

/-! Compare the full cyclic counts with the rows and columns present in the square. -/
namespace Erdos176.Cap
open Finset Four Stability Cycle Grid
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


variable {w G : ZMod (k+1) → ℤ}

lemma complete_count (hw : binary w) (hg : binary G) (S : Finset (ZMod (k+1))) :
    2*(∑ i, ∑ j, failed w G S i j)=amount G S := by
  have he (i : ZMod (k+1)) :
      (∑ j, failed w G S i j)=∑ d ∈ S, direction (G i) (G (i-d)) (w d) := by
    have hs : S=univ.filter (fun d => d ∈ S) := by ext; simp
    conv => rhs; rw [hs,sum_filter]
    apply Fintype.sum_equiv (Equiv.subLeft i)
    intro j
    simp [failed,crosses]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun d _ => one_way hg d (hw d)

lemma border_count (hw : binary w) (hg : binary G) (S : Finset (ZMod (k+1))) :
    2*Grid.square k (failed w G S) ≤ amount G S ∧
    amount G S ≤ 2*Grid.square k (failed w G S)+4*(k:ℤ) := by
  have hh := complete_count hw hg S
  have hu (i j) : 0 ≤ failed w G S i j ∧ failed w G S i j ≤ 1 := by
    unfold failed crosses direction
    split
    · split
      · exact gap_bounds _ _
      · decide
    · decide
  have hx := square_le (u:=failed w G S) (fun i j => (hu i j).1)
  have h1 := sum_le_sum (s:=range k) (fun i _ => (hu i k).2)
  have h2 := sum_le_sum (s:=range k) (fun j _ => (hu k j).2)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h1 h2
  have h3 : failed w G S k k=0 := by simp [failed,crosses,direction,gap]
  rw [cycle_square,h3] at hh hx
  omega

lemma full_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k) :
    (k:ℤ)^2-1 ≤ 2*amount (maincol k f) univ := by
  let H := maincol k f
  have hg : binary H := fun _ => safe.sign _
  have hx := complete_count hg hg univ
  simp only [failed,mem_univ,if_true] at hx
  have he := across hg hg
  have hh : Grid.square k (fun i j => gap (H i) (H j)) ≤ ∑ i, ∑ j, gap (H i) (H j) :=
    square_le (fun _ _ => (gap_bounds _ _).1)
  have hu : Grid.square k (fun i j => gap (H i) (H j)) =
      (∑ i ∈ range k, ∑ j ∈ range k, gap (f (i*(k+1))) (f (j*(k+1)))) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    simp only [H,maincol,val_cast (p:=k+1) i (by omega),val_cast (p:=k+1) j (by omega)]
  change _ ≤ 2*amount H univ
  linarith only [hx,he,hh,hu,main_bound safe hk]


end Erdos176.Cap
