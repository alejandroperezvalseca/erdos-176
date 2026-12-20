import Erdos176.Center.Moving

/-! Two windows with a common middle segment give both a row estimate and a pair estimate. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j : ℕ} {x y d : ℤ}

def gain (k : ℕ) (f : ℕ → ℤ) (x d : ℤ) :=
  if d=0 then (0:ℤ) else atIdx f x*window k f x d

def count (k : ℕ) (f : ℕ → ℤ) (x : ℤ) := ∑ d ∈ steps k x, gain k f x d

lemma count_eq (hk : 1 ≤ k) (hx : inside k x) (f : ℕ → ℤ) :
    count k f x=atIdx f x*readings k 0 f x := by
  rw [count,← sum_erase_add _ _ (zero_step hk hx),readings,mul_sum]
  simp only [gain,ite_true,add_zero,Nat.cast_zero,zero_mul,sub_zero]
  exact sum_congr rfl fun _ hd => if_neg (mem_erase.mp hd).1

lemma gain_nonneg (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : inside k x) (hd : d ∈ steps k x) : 0 ≤ gain k f x d := by
  unfold gain
  split
  · exact le_rfl
  next hn =>
    have hy := (mem_steps hk).mp hd
    have hu := between hx hy (s:=1) (by omega) (by omega)
    rw [one_mul] at hu
    have hb : x+d+((k-1:ℕ):ℤ)*d=x+k*d := by
      rw [Nat.cast_sub hk,Nat.cast_one]
      ring
    have hh := abs_le.mp (signed_small safe _ d hn hu.1 hu.2 (by rw [hb];exact hy.1)
      (by rw [hb];exact hy.2))
    unfold window
    rw [sum_range_succ']
    have he (r : ℕ) : x+((r+1:ℕ):ℤ)*d=x+d+r*d := by push_cast;ring
    simp only [he,Nat.cast_zero,zero_mul,add_zero]
    change -(1:ℤ) ≤ ∑ r ∈ range k, atIdx f (x+d+r*d) ∧
        (∑ r ∈ range k, atIdx f (x+d+r*d)) ≤ 1 at hh
    rcases at_sign safe.sign x with h|h <;> rw [h] <;> linarith

lemma reverse_window (k : ℕ) (f : ℕ → ℤ) (x d : ℤ) :
    window k f (x+k*d) (-d)=window k f x d := by
  unfold window
  conv => lhs;rw [reverse_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.add_sub_cancel,Nat.cast_sub (show i≤k by omega)]
  congr 1
  ring

lemma pair_gain (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hx : inside k x)
    (hy : inside k y) (he : y=x+((k:ℤ)+1)*d) :
    1-atIdx f x*atIdx f y ≤ gain k f x d+gain k f y (-d) := by
  by_cases hn : d=0
  · subst d
    simp only [mul_zero,add_zero] at he
    subst y
    rcases at_sign safe.sign x with h|h <;> simp [gain,h]
  have hw : window k f y (-d)-window k f x d = atIdx f y-atIdx f x := by
    have hh := window_move k f x d
    rw [← he] at hh
    rw [show window k f y (-d)=window k f (x+d) d by
      rw [← reverse_window k f (x+d) d,show x+d+(k:ℤ)*d=y by rw [he]; ring]]
    exact hh
  have hz : inside k (x+k*d) := by
    unfold inside at *
    rcases le_total d 0 with h|h
    · have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤k by omega) h
      constructor <;> linarith
    · have := mul_nonneg (show (0:ℤ)≤k by omega) h
      constructor <;> linarith
  have he' : y+k*(-d)=x+d := by rw [he];ring
  have hu : inside k (y+k*(-d)) := by
    rw [he']
    simpa using between hx hz (s:=1) (by omega) (by omega)
  have hg := gain_nonneg safe hk hx ((mem_steps hk).mpr hz)
  have hg' := gain_nonneg safe hk hy ((mem_steps hk).mpr hu)
  simp only [gain,if_neg hn,if_neg (neg_ne_zero.mpr hn)] at hg hg' ⊢
  rcases at_sign safe.sign x with h|h <;> rcases at_sign safe.sign y with h'|h' <;>
    rw [h,h'] at hw <;> rw [h] at hg <;> rw [h'] at hg' <;> rw [h,h'] <;> linarith

end Erdos176.Center
