import Erdos176.Linear.Cosets
import Erdos176.Grid.Across

/-! The two endpoint factors are centered within the columns modulo k. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

def G (k : ℕ) (f : ℕ → ℤ) (x : ℕ) := ap k f (x%k) k
def e (k : ℕ) (f : ℕ → ℤ) (x : ℕ) := (k:ℤ)*f x-G k f x

lemma sign_abs (hf : Period.Signs f) (x : ℕ) : |f x|=1 := by
  rcases hf x with h|h <;> rw [h] <;> decide

lemma e_abs (hf : Period.Signs f) (k x : ℕ) : |e k f x| ≤ 2*(k:ℤ) := by
  have he : |(k:ℤ)*f x|=k := by
    rw [abs_mul,sign_abs hf,abs_of_nonneg (Nat.cast_nonneg _),mul_one]
  refine (abs_sub _ _).trans ?_
  rw [he,two_mul]
  exact add_le_add le_rfl (ap_abs hf _ _ _)

lemma e_zero (k : ℕ) (f : ℕ → ℤ) {b : ℕ} (hb : b<k) :
    ap k (e k f) b k=0 := by
  have hh (t : ℕ) : G k f (b+t*k) = ap k f b k := by
    rw [G,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
  rw [ap]
  simp only [e,hh,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact sub_self _

lemma G_sum (safe : Safe (size k) k f) (hk : 4 ≤ k)
    (hj : 0<j) (hl : j<k) (a : ℕ) :
    |ap k (G k f) a j| ≤ 5*(k:ℤ) := by
  letI : NeZero k := ⟨by omega⟩
  have hn : (j:ZMod k)≠0 := by
    intro he
    have := val_cast j hl
    rw [he,ZMod.val_zero] at this
    omega
  have ht := full_bound safe hk (by omega : k ≤ k+1) hn (a:ZMod k)
  rw [full,← Grid.sum_range_cycle] at ht
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun t _ => ?_))) ht
  rw [G,totals,mul_comm (j:ZMod k),← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast]

lemma row_fit (safe : Safe (size k) k f) (hk : 4 ≤ k)
    (hj : 0<j) (hl : j<k) (hc : t<k-1) (hb : b<k) :
    |ap k f (t*(k-j)+b) j| ≤ 3 := by
  let x := t*(k-j)+b
  have he : x+(k-2)*j < size k := by
    have hh := Nat.mul_le_mul_right (k-j) (by omega : t ≤ k-2)
    have hx : (k-2)*(k-j)+(k-2)*j+k=size k := by
      rw [← mul_add,Nat.sub_add_cancel hl.le,← Nat.succ_mul,
        show (k-2).succ=k-1 by omega,size]
    unfold x
    omega
  have hs : |ap (k-1) f x j| ≤ 2 := by
    by_cases hz : j ≤ x
    · have hq : (k-1)*j=(k-2)*j+j := by
        rw [← Nat.succ_mul,show (k-2).succ=k-1 by omega]
      have h := short_left safe (by omega) (x-j) j hj (by omega)
      rwa [Nat.sub_add_cancel hz] at h
    · have h := Nat.mul_le_mul_left k (by omega : j ≤ k-1)
      rw [mul_comm k j,mul_comm k (k-1),← size] at h
      have hy : j*k=(k-1)*j+j := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k),mul_comm]
      exact short_right safe (by omega) x j hj (by omega)
  have he1 := ap_succ (k-1) x j f
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he1
  change |ap k f x j| ≤ 3
  rw [he1,abs_le]
  have := safe.sign (x+(k-1)*j)
  rw [abs_le] at hs
  omega

end Erdos176.Linear
