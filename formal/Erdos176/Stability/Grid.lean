import Erdos176.Four.Interlace
import Erdos176.Four.Sum

/-! The grid of (k+1)-term progressions in a word of length k². -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

/-- Split an interval into consecutive blocks of a fixed size. -/
lemma blocks (F : ℕ → ℤ) (m s : ℕ) :
    (∑ a ∈ range (m*s), F a) = ∑ i ∈ range m, ∑ b ∈ range s, F (i*s+b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

/-- Endpoints separated by a positive step in the same column of a square array. -/
lemma slice (F : ℕ → ℕ → ℤ) (k : ℕ) :
    (∑ t ∈ range (k-1), ∑ c ∈ range (k-(t+1)), F c (c+(t+1))) =
      ∑ c ∈ range k, ∑ r ∈ range k, if c<r then F c r else 0 := by
  have E (t : ℕ) :
      (∑ c ∈ range (k-(t+1)), F c (c+(t+1))) =
        ∑ c ∈ range k, if c+(t+1)<k then F c (c+(t+1)) else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp only [mem_range, mem_filter]
    omega
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun t _ => c+(t+1)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter,mem_range] at ht ⊢
    omega
  · intro t _ u _ h
    dsimp at h
    omega
  · intro r hr
    simp only [mem_filter,mem_range] at hr
    refine ⟨r-c-1, ?_, ?_⟩
    · simp only [mem_filter,mem_range]
      omega
    · dsimp
      omega
  · intro t _
    rfl

def width (k d : ℕ) := (k-d)*k

def total (k : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  ∑ t ∈ range (k-1), ∑ a ∈ range (width k (t+1)), F a (t+1)

def slot (f : ℕ → ℤ) (i a d : ℕ) := f (a+i*d)

def corr (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  total k (fun a d => slot f i a d * slot f j a d)

def twin (k : ℕ) (f : ℕ → ℤ) (i j : ℕ) :=
  corr k f i j + corr k f (k-i) (k-j)

def dotZ (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  total k (fun a d => ap (k+1) f a d * slot f i a d)

def drift (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  dotZ k f i + dotZ k f (k-i)

def budget (k : ℕ) (f : ℕ → ℤ) :=
  total k (fun a d => (ap (k+1) f a d)^2)

lemma width_eq (d : ℕ) (hd : d ≤ k) : width k d + k*d = k^2 := by
  unfold width
  rw [Nat.sub_mul, mul_comm d k, sq]
  have := Nat.mul_le_mul_left k hd
  omega

lemma shift_eq (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (f : ℕ → ℤ) :
    twin k f (k-i) (k-j) = twin k f i j := by
  unfold twin
  rw [Nat.sub_sub_self hi, Nat.sub_sub_self hj, add_comm]

lemma corr_symm (k i j : ℕ) (f : ℕ → ℤ) : corr k f i j = corr k f j i := by
  unfold corr
  simp only [mul_comm (slot f i _ _)]

lemma twin_symm (k i j : ℕ) (f : ℕ → ℤ) : twin k f i j = twin k f j i := by
  unfold twin
  rw [corr_symm k i j, corr_symm k (k-i) (k-j)]

lemma total_one (k : ℕ) (hk : 1 ≤ k) :
    2*total k (fun _ _ => 1) = (k:ℤ)^2*(k-1) := by
  have hu (t : ℕ) (ht : t ∈ range (k-1)) :
      (∑ _ ∈ range (width k (t+1)), (1:ℤ)) =
        ((k:ℤ)-((t+1:ℕ):ℤ))*k := by
    rw [mem_range] at ht
    simp [width,Nat.cast_sub (show t+1 ≤ k by omega)]
  unfold total
  rw [sum_congr rfl hu, ← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have ht := triangle (k-1)
  rw [Nat.cast_sub hk] at ht ⊢
  push_cast at ht ⊢
  linarith only [congrArg (fun z : ℤ => z*(k:ℤ)) ht]

lemma twin_diag (h : Period.Signs f) (k i : ℕ) (hk : 1 ≤ k) :
    twin k f i i = (k:ℤ)^2*(k-1) := by
  have he (j : ℕ) : corr k f j j = total k (fun _ _ => 1) := by
    unfold corr
    congr 1
    funext a d
    unfold slot
    rcases h (a+j*d) with h1|h1 <;> rw [h1] <;> norm_num
  rw [twin,he,he,← two_mul,total_one k hk]

end Erdos176.Stability
