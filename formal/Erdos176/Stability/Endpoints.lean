import Erdos176.Stability.Grid

/-! Gather both orientations at a single endpoint. The neighbouring points form a full k-term progression. -/
namespace Erdos176.Stability
open Finset Four
variable {n k : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000

lemma orient (k : ℕ) (g : ℕ → ℕ → ℤ) :
    (∑ t ∈ range (k-1), ∑ c ∈ range (k-(t+1)),
        (g c (c+(t+1)) + g (c+(t+1)) c)) =
    ∑ c ∈ range k, ((∑ r ∈ range k, g c r) - g c c) := by
  simp only [sum_add_distrib]
  rw [slice g, slice (fun c r => g r c)]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [← sum_add_distrib]
  have hi (r : ℕ) :
      (if c<r then g c r else 0)+(if r<c then g c r else 0) =
        g c r-(if c=r then g c c else 0) := by
    rcases lt_trichotomy c r with h|h|h
    · simp [h,not_lt.mpr h.le,h.ne]
    · subst r
      simp
    · simp [h,not_lt.mpr h.le,Ne.symm h.ne]
  simp only [hi,sum_sub_distrib]
  simp [hc]

lemma anchor_eq (k j : ℕ) (hj : j ≤ k) (f : ℕ → ℤ) :
    twin k f 0 j =
      ∑ c ∈ range k, ∑ b ∈ range k,
        (f (c*k+b) * ap k f (c*(k-j)+b) j - f (c*k+b)*f (c*k+b)) := by
  let G (c r : ℕ) := ∑ b ∈ range k, f (c*k+b)*f (c*(k-j)+b+r*j)
  have he (c : ℕ) : c*(k-j)+c*j=c*k := by rw [← mul_add,Nat.sub_add_cancel hj]
  have hx (c b : ℕ) : c*(k-j)+b+c*j=c*k+b := by have := he c; omega
  have he1 (c b d : ℕ) : c*(k-j)+b+(c+d)*j=c*k+b+j*d := by
    rw [add_mul,mul_comm d j]
    have := he c
    omega
  have he2 (c b d : ℕ) : (c+d)*(k-j)+b+c*j=c*k+b+(k-j)*d := by
    rw [add_mul,mul_comm d (k-j)]
    have := he c
    omega
  have eq : twin k f 0 j = ∑ t ∈ range (k-1), ∑ c ∈ range (k-(t+1)),
        (G c (c+(t+1)) + G (c+(t+1)) c) := by
    simp only [twin,corr,total,slot,width,Nat.sub_zero,zero_mul,add_zero,blocks,
      G,he1,he2,show ∀ c b d : ℕ, (c+d)*k+b=c*k+b+k*d from fun c b d => by ring,
      sum_add_distrib]
  rw [eq,orient]
  apply sum_congr rfl
  intro c _
  unfold G
  conv => lhs; lhs; rw [sum_comm]
  simp only [ap,hx,mul_sum, sum_sub_distrib]

lemma anchor (safe : Safe (k^2) k f) (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    -2*(k:ℤ)^2 ≤ twin k f 0 j ∧ twin k f 0 j ≤ 0 := by
  rw [anchor_eq _ _ hjk]
  have go (c : ℕ) (hc : c ∈ range k) (b : ℕ) (hb : b ∈ range k) :
      -2 ≤ f (c*k+b) * ap k f (c*(k-j)+b) j - f (c*k+b)*f (c*k+b) ∧
        f (c*k+b) * ap k f (c*(k-j)+b) j - f (c*k+b)*f (c*k+b) ≤ 0 := by
    rw [mem_range] at hc hb
    have hh := Nat.mul_le_mul_right (k-j) (show c ≤ k-1 by omega)
    have h1 : (k-1)*(k-j)+(k-1)*j+k=k^2 := by
      rw [← mul_add,Nat.sub_add_cancel hjk,Nat.sub_mul,one_mul,sq]
      have := Nat.mul_le_mul_right k (show 1 ≤ k by omega)
      omega
    have h2 := abs_le.mp (safe.small (c*(k-j)+b) j hj (by omega))
    rcases safe.sign (c*k+b) with h|h <;> rw [h] <;> simp only [one_mul,neg_mul] <;> omega
  have h1 := sum_le_sum (s:=range k) (fun c hc => sum_le_sum (s:=range k)
    (fun b hb => (go c hc b hb).1))
  have h2 := sum_le_sum (s:=range k) (fun c hc => sum_le_sum (s:=range k)
    (fun b hb => (go c hc b hb).2))
  simp only [sum_const,card_range,nsmul_eq_mul,mul_zero] at h1 h2
  constructor <;> linarith

end Erdos176.Stability
