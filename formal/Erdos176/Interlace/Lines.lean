import Erdos176.Interlace.Words

/-! A row or column of the smaller square extends by one sign. -/
namespace Erdos176.Interlace
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r t a L : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma forward_line (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (u r : ℕ) (hr : 0<r) (he : u+(k-1)*r<k^2) :
    |ap (k-1) f u r| ≤ 2 := by
  have hh := safe.small u r hr he
  have hx := ap_succ (k-1) u r f
  rw [Nat.sub_add_cancel hk] at hx
  rw [abs_le] at hh ⊢
  rcases safe.sign (u+(k-1)*r) with hs|hs <;> omega

lemma strip_lines (safe : Safe (k^2) k f) (hk : 2 ≤ k) (ha : a<k) (hi : i<k-1) :
    |∑ v ∈ range (k-1), corner k (move a f) i v| ≤ 2 ∧
    |∑ v ∈ range (k-1), corner k (move a f) v i| ≤ 2 := by
  have he : (k-1)*k+k=k^2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k),sq]
  have hx : |ap (k-1) f (a+i) k| ≤ 2 := by
    by_cases h : a+i<k
    · exact forward_line safe (by omega) _ _ (by omega) (by omega)
    have hh := safe.small (a+i-k) k (by omega) (by omega)
    have hs := split_ap 1 (k-1) (a+i-k) k f
    rw [show 1+(k-1)=k by omega,one_mul,Nat.sub_add_cancel (by omega : k ≤ a+i)] at hs
    rw [show ap 1 f (a+i-k) k=f (a+i-k) by simp [ap]] at hs
    rw [abs_le] at hh ⊢
    rcases safe.sign (a+i-k) with hs'|hs' <;> omega
  have hy : |ap (k-1) f (a+k*i) 1| ≤ 2 := by
    have hu := Nat.mul_le_mul_right k (show i+1≤k-1 by omega)
    rw [Nat.add_mul,one_mul,mul_comm i k] at hu
    exact forward_line safe (by omega) _ _ (by decide) (by rw [mul_one];omega)
  constructor
  · simpa only [ap,corner,move,mul_comm _ k,add_assoc,add_comm i] using hx
  · simpa only [ap,corner,move,mul_one,add_assoc] using hy

lemma strip_turns (safe : Safe (k^2) k f) (hk : 2 ≤ k) (ha : a<k) :
    (∑ i ∈ range (k-1), ∑ v ∈ range (k-1), turn k (move a f) i v) ≤ 8*((k:ℤ)-1) := by
  let g := move a f
  let A (i v : ℕ) := Grid.diagonal k g i*(corner k g i v-corner k g v i)
  have he (i v : ℕ) : turn k (move a f) i v = A i v+A v i := by unfold turn A g; ring
  have h1 (i) (hi : i ∈ range (k-1)) : ∑ v ∈ range (k-1), A i v ≤ 4 := by
    have hh := strip_lines safe hk ha (mem_range.mp hi)
    have := abs_le.mp hh.1
    have := abs_le.mp hh.2
    unfold A Grid.diagonal g
    rw [← mul_sum,sum_sub_distrib]
    rcases moved safe.sign a (i*(k+1)) with g'|g' <;> rw [g'] <;> omega
  have h := sum_le_sum h1
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h
  simp only [he,sum_add_distrib]
  conv => lhs; rhs; rw [sum_comm]
  linarith only [h]

end Erdos176.Interlace
