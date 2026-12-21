import Erdos176.Linear.Row

/-! A slot sum and both endpoint signs when the last row is omitted. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def Z (k : ℕ) (f : ℕ → ℤ) (a d : ℕ) :=
  if 0<d ∧ a+k*d<size k then ap (k+1) f a d else 0

def S (k : ℕ) (f : ℕ → ℤ) (a d : ℕ) :=
  if 0<d ∧ a+(k-1)*d<size k then ap k f a d else 0

lemma shift_point (hk : 1 ≤ k) (d : ℕ) : (k-1)*d+d=k*d := by
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]

lemma S_bound (safe : Safe (size k) k f) (a d : ℕ) : |S k f a d| ≤ 1 := by
  unfold S
  split
  next h => exact safe.small a d h.1 h.2
  next => decide

lemma endpoint (hk : 1 ≤ k) (f : ℕ → ℤ) (hd : 0<d) (ha : a+k*d<size k) :
    Z k f a d = f a+S k f (a+d) d ∧ Z k f a d = f (a+k*d)+S k f a d := by
  have := shift_point hk d
  simp only [Z,S,if_pos (show 0<d ∧ a+k*d<size k by omega),
    if_pos (show 0<d ∧ a+d+(k-1)*d<size k by omega),
    if_pos (show 0<d ∧ a+(k-1)*d<size k by omega),ap_succ]
  constructor <;> linarith only [Period.step_move k a d f]

lemma Z_bound (safe : Safe (size k) k f) (hk : 1 ≤ k) (a d : ℕ) :
    |Z k f a d| ≤ 2 := by
  by_cases hh : 0<d ∧ a+k*d<size k
  · rw [(endpoint hk f hh.1 hh.2).1]
    have := abs_le.mp (S_bound safe (a+d) d)
    have := safe.sign a
    rw [abs_le]
    omega
  rw [Z,if_neg hh]
  decide

lemma Z_hit (safe : Safe (size k) k f) (hk : 1 ≤ k) (a d : ℕ) :
    f a * Z k f a d = |Z k f a d| ∧ f (a+k*d) * Z k f a d = |Z k f a d| := by
  by_cases hh : 0<d ∧ a+k*d<size k
  · obtain ⟨hl,hr⟩ := endpoint hk f hh.1 hh.2
    have hu := abs_le.mp (S_bound safe (a+d) d)
    have hv := abs_le.mp (S_bound safe a d)
    constructor
    · rcases safe.sign a with h|h
      · rw [h,one_mul,abs_of_nonneg (by omega)]
      rw [h,neg_mul,one_mul,abs_of_nonpos (by omega)]
    rcases safe.sign (a+k*d) with h|h
    · rw [h,one_mul,abs_of_nonneg (by omega)]
    rw [h,neg_mul,one_mul,abs_of_nonpos (by omega)]
  simp [Z,hh]

def read (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  Stability.total k (fun a d => Z k f a d * slot (e k f) i a d)

def energy (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  read k f i+read k f (k-i)

end Erdos176.Linear
