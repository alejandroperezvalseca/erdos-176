import Erdos176.Cycle.Count

/-! The row sums and column sums of the square leave at most k exceptional ordered pairs. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def corner (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) := f (k*j+i)
def diagonal (k : ℕ) (f : ℕ → ℤ) (i : ℕ) := f (i*(k+1))
def turn (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  (diagonal k f i-diagonal k f j)*(corner k f i j-corner k f j i)

variable {i j : ℕ}

lemma corner_first (k i j : ℕ) (f : ℕ → ℤ) :
    Cycle.path k f i j 1 = corner k f i j := by
  have he : pos k i j 1 = ((k*j+i:ℕ):ℤ) := by unfold pos; push_cast; ring
  rw [Cycle.path,he,Int.toNat_natCast,corner]

lemma second_bound (safe : Safe (k^2) k f) (hk : 2 ≤ k)
    (hi : i<k) (hj : j<k) (hn : i≠j) :
    |ap k (Cycle.path k f i j) 1 1 + diagonal k f i - corner k f i j| ≤ 1 := by
  have ha := pos_middle hi hj hn (t:=2) (by decide) hk
  have hb : 0 ≤ pos k i j (k+1) ∧ pos k i j (k+1)< (k:ℤ)^2 := by
    rw [pos_end]
    have he := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ k-1 by omega)
      (show (0:ℤ) ≤ k+1 by omega)
    exact ⟨by positivity,by linarith⟩
  have he (r : ℕ) : pos k i j (2+r) = pos k i j 2+(r:ℤ)*(i-j:ℤ) := by
    unfold pos
    rw [Nat.cast_add]; ring
  rw [show k+1=2+(k-1) by omega,he] at hb
  have h := signed_small safe (pos k i j 2) ((i:ℤ)-j) (by omega) ha.1
    (by linarith) hb.1 hb.2
  have hh : |ap k (Cycle.path k f i j) 2 1| ≤ 1 := by simpa only [ap,Cycle.path,mul_one,he] using h
  have hm := Period.step_move k 1 1 (Cycle.path k f i j)
  rw [mul_one,add_comm 1 k,path_end,corner_first,show (1:ℕ)+1=2 by decide] at hm
  rw [abs_le] at hh ⊢
  unfold diagonal
  omega

lemma corner_cases (a b y z r : ℤ)
    (ha : sign a) (hb : sign b) (hy : sign y) (hz : sign z)
    (h1 : |r+a-y| ≤ 1) (h2 : |r+b-z| ≤ 1) :
    0 ≤ (a-b)*(y-z) ∧ (a≠b → (a-b)*(y-z)<4 → r+a-y=a) := by
  rw [abs_le] at h1 h2
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num <;> omega

lemma turn_cases (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hi : i<k) (hj : j<k) :
    0 ≤ turn k f i j ∧ (diagonal k f i ≠ diagonal k f j → turn k f i j<4 →
      ap k (Cycle.path k f i j) 2 1 = diagonal k f i) := by
  by_cases hn : i=j
  · subst j
    simp [turn]
  have h1 := second_bound safe hk hi hj hn
  have h2 := second_bound safe hk hj hi (Ne.symm hn)
  rw [← sum_symmetric k f i j] at h2
  have hh := corner_cases _ _ _ _ _ (safe.sign _) (safe.sign _) (safe.sign _)
    (safe.sign _) h1 h2
  refine ⟨hh.1,fun he ht => ?_⟩
  have hr := hh.2 he ht
  have hm := Period.step_move k 1 1 (Cycle.path k f i j)
  rw [mul_one,add_comm 1 k,path_end,corner_first,show (1:ℕ)+1=2 by decide] at hm
  change ap k (Cycle.path k f i j) 1 1 + f (i*(k+1)) - corner k f i j = f (i*(k+1)) at hr
  unfold diagonal
  omega

lemma lines (safe : Safe (k^2) k f) (i : ℕ) (hi : i<k) :
    |∑ j ∈ range k, corner k f i j| ≤ 1 ∧ |∑ j ∈ range k, corner k f j i| ≤ 1 := by
  have h0 : k-1+1=k := by omega
  have he : (k-1)*k+k=k^2 := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,h0,sq]
  have hu := Nat.mul_le_mul_right k (show i≤k-1 by omega)
  constructor
  · have hh := safe.small i k (by omega) (by omega)
    simpa only [ap,corner,mul_comm _ k,add_comm i] using hh
  · have hh := safe.small (k*i) 1 (by decide) (by rw [mul_one,mul_comm k i];omega)
    simpa only [ap,corner,mul_one] using hh

lemma turn_total (safe : Safe (k^2) k f) :
    (∑ i ∈ range k, ∑ j ∈ range k, turn k f i j) ≤ 4*(k:ℤ) := by
  let A (i j : ℕ) := diagonal k f i*(corner k f i j-corner k f j i)
  have he (i j : ℕ) : turn k f i j = A i j+A j i := by unfold turn A; ring
  have h1 (i) (hi : i ∈ range k) : ∑ j ∈ range k, A i j ≤ 2 := by
    have hh := lines safe i (mem_range.mp hi)
    have := abs_le.mp hh.1
    have := abs_le.mp hh.2
    unfold A diagonal
    rw [← mul_sum,sum_sub_distrib]
    rcases safe.sign (i*(k+1)) with g|g <;> rw [g] <;> omega
  have h := sum_le_sum h1
  rw [sum_const,card_range,nsmul_eq_mul] at h
  simp only [he,sum_add_distrib]
  conv => lhs; rhs; rw [sum_comm]
  linarith only [h]


end Erdos176.Grid
