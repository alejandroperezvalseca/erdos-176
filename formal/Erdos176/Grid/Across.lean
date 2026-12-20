import Erdos176.Grid.First
import Erdos176.Grid.Turn

/-! Complete the square to a cycle by adding a single row and column. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def crosses (w G : ZMod p → ℤ) (i j : ZMod p) :=
  direction (G i) (G j) (w (i-j))

def failed (w G : ZMod p → ℤ) (S : Finset (ZMod p)) (i j : ZMod p) :=
  if i-j ∈ S then crosses w G i j else 0

def square (k : ℕ) (u : ZMod (k+1) → ZMod (k+1) → ℤ) :=
  ∑ i ∈ range k, ∑ j ∈ range k, u i j

variable [NeZero p] {h : ℕ} {w G : ZMod p → ℤ}

lemma across (hw : binary w) (hg : binary G) :
    2*(∑ i, ∑ j, crosses w G i j) = ∑ i, ∑ j, gap (G i) (G j) := by
  have H (i : ZMod p) (F : ZMod p → ℤ) :
      (∑ j, F j) = ∑ d, F (i-d) :=
    Fintype.sum_equiv (Equiv.subLeft i) _ _ (by intro j; simp)
  have he (i : ZMod p) :
      (∑ j, crosses w G i j) = ∑ d, direction (G i) (G (i-d)) (w d) := by
    conv => lhs;rw [H i]
    simp [crosses]
  have hg' (i : ZMod p) :
      (∑ j, gap (G i) (G j)) = ∑ d, gap (G i) (G (i-d)) := H i _
  simp_rw [he,hg']
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  rw [mul_sum]
  exact sum_congr rfl fun d _ => one_way hg d (hw d)

lemma sum_range_cycle (F : ZMod p → ℤ) :
    (∑ i ∈ range p, F i) = ∑ i, F i := by
  refine sum_bij (fun i _ => (i:ZMod p)) (by intro _ _; exact mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    exact cast_inj_lt i j (mem_range.mp hi) (mem_range.mp hj) he
  · intro j _
    exact ⟨j.val,mem_range.mpr (ZMod.val_lt j),ZMod.natCast_zmod_val j⟩
  · intro _ _; rfl

omit [NeZero p] in
lemma cycle_square (u : ZMod (k+1) → ZMod (k+1) → ℤ) :
    (∑ i, ∑ j, u i j)=square k u +
      (∑ i ∈ range k, u i k)+(∑ j ∈ range k, u k j)+u k k := by
  have he (i : ZMod (k+1)) :
      (∑ j, u i j) = ∑ j ∈ range (k+1), u i j := (sum_range_cycle (u i)).symm
  rw [← sum_range_cycle]
  simp_rw [he,sum_range_succ,sum_add_distrib]
  unfold square
  ring

omit [NeZero p] in
lemma square_le {u : ZMod (k+1) → ZMod (k+1) → ℤ} (hu : ∀ i j, 0 ≤ u i j) :
    square k u ≤ ∑ i, ∑ j, u i j := by
  rw [cycle_square]
  have h1 := sum_nonneg (s:=range k) (fun i _ => hu i k)
  have h2 := sum_nonneg (s:=range k) (fun j _ => hu k j)
  have h3 := hu k k
  omega

omit [NeZero p] in
lemma cross_lower (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    {w : ZMod (k+1) → ℤ} (hw : binary w) :
    (k:ℤ)^2-1 ≤ 4*(square k (crosses w (maincol k f))+2*k) := by
  let G := maincol k f
  have hg : binary G := fun _ => safe.sign _
  have hh := across hw hg
  have hg' : square k (fun i j => gap (G i) (G j)) ≤ ∑ i, ∑ j, gap (G i) (G j) :=
    square_le (fun _ _ => (gap_bounds _ _).1)
  have hmain := main_bound safe hk
  have HE : square k (fun i j => gap (G i) (G j)) =
      (∑ i ∈ range k, ∑ j ∈ range k, gap (f (i*(k+1))) (f (j*(k+1)))) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    simp only [G,maincol,val_cast (p:=k+1) i (by omega),val_cast (p:=k+1) j (by omega)]
  have hu (i j) : crosses w G i j ≤ 1 := by
    unfold crosses direction
    split
    · exact (gap_bounds _ _).2
    · decide
  have h1 := sum_le_sum (s:=range k) (fun i _ => hu i k)
  have h2 := sum_le_sum (s:=range k) (fun j _ => hu k j)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h1 h2
  have h3 : crosses w G k k=0 := by simp [crosses,direction,gap]
  rw [cycle_square,h3] at hh
  change _ ≤ 4*(square k (crosses w G)+2*k)
  linarith only [hh,h1,h2,hmain,hg',HE]


end Erdos176.Grid
