import Erdos176.Linear.Boundary

/-! Each reflected pair with mixed endpoints determines a transition, up to orientation. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def switchAt (R : Finset (ZMod k)) (y d : ZMod k) :=
  y ∉ R ∧ y-d ∈ R ∧ y+d ∈ R

instance (R : Finset (ZMod k)) (y d : ZMod k) : Decidable (switchAt R y d) := by
  unfold switchAt
  infer_instance

def mark (R : Finset (ZMod k)) (y d : ZMod k) : ℤ := if switchAt R y d then 1 else 0

def rows (R : Finset (ZMod k)) (d : ℕ) :=
  (range k).filter (fun y : ℕ => switchAt R y d)

def weight (R : Finset (ZMod k)) (h : ℕ) (u : ℕ → ℤ) :=
  ∑ t ∈ range (h-1), ∑ _ ∈ rows R (t+1), u (t+1)

def triples (R : Finset (ZMod k)) (h : ℕ) := weight R h (fun _ => 1)

lemma mark_zero (R : Finset (ZMod k)) (y : ZMod k) : mark R y 0=0 := by
  by_cases hh : y∈R <;> simp [mark,switchAt,hh]

lemma mark_neg (R : Finset (ZMod k)) (y d : ZMod k) : mark R y (-d)=mark R y d := by
  simp only [mark,switchAt,sub_neg_eq_add,← sub_eq_add_neg,and_comm]

lemma mark_nonneg (R : Finset (ZMod k)) (y d : ZMod k) : 0 ≤ mark R y d := by
  unfold mark
  split <;> decide

variable [NeZero k] {h : ℕ}

lemma reflected (R : Finset (ZMod k)) (hm : m≤k)
    (hs : ∀ t : ℕ, t<m → (t:ZMod k)∈R) (y : ZMod k) :
    (∑ z ∈ range m, crossing R y (2*y-z)) ≤ ∑ d, mark R y d := by
  have he (z : ℕ) (hz : z ∈ range m) :
      crossing R y (2*y-z) = mark R y (y-z) := by
    have hu := hs z (mem_range.mp hz)
    have hh : y+(y-z) = 2*y-z := by ring
    simp only [crossing,mark,switchAt,sub_sub_cancel,hu,hh,true_and]
  rw [sum_congr rfl he,← subtract_sum (mark R y) y,← Grid.sum_range_cycle]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => mark_nonneg _ _ _

lemma opposite_sum (hp : 2*h=k+1) (R : Finset (ZMod k)) (y : ZMod k) :
    (∑ d, mark R y d) = 2*∑ t ∈ range (h-1), mark R y ((t+1:ℕ):ZMod k) := by
  rw [← Grid.sum_range_cycle]
  have hx : k = (h-1)+(h-1)+1 := by omega
  conv => lhs;arg 1;rw [hx]
  rw [sum_range_succ',Nat.cast_zero,mark_zero,add_zero,sum_range_add,two_mul]
  congr 1
  conv => lhs;rw [Cycle.reverse_sum]
  refine sum_congr rfl fun t ht => ?_
  have hi := mem_range.mp ht
  have he : ((h-1+(h-1-1-t)+1:ℕ):ZMod k) = -((t+1:ℕ):ZMod k) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,show h-1+(h-1-1-t)+1+(t+1)=k by omega,ZMod.natCast_self]
  rw [he,mark_neg]

lemma triples_lower (hp : 2*h=k+1) (R : Finset (ZMod k)) (hm : m≤k)
    (hs : ∀ t : ℕ, t<m → (t:ZMod k) ∈ R) :
    countAll R m ≤ 2*triples R h := by
  unfold countAll countAt
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun y _ => reflected R hm hs y)).trans ?_
  simp_rw [opposite_sum hp]
  rw [← mul_sum,sum_comm]
  unfold triples weight
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← Grid.sum_range_cycle,rows,sum_filter]
  rfl

end Erdos176.Linear
