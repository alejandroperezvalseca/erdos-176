import Erdos176.Period.Lines

/-! The period 2k. For step k−1, the starting parity determines the sum.
For step k, four out of 2k starting residues already have squared sum one. -/
namespace Erdos176.Period
open Finset
variable {k : ℕ} {f : ℕ → ℤ}

lemma double_penultimate (hk : 3 ≤ k) (ho : k%2=1)
    (hc : Cyclic (2*k) f) (hv : Avoids k f) :
    line (2*k) k f (k-1) ≤ ((2*k:ℕ):ℤ) := by
  let g (x : ℕ) := ap k f x (k-1)
  have hg : Cyclic (2*k) g := hc.ap k (k-1)
  have h : Cyclic (k-1) g := by
    intro x
    have e : k*(k-1) = 2*k*(k/2) := by
      conv => lhs; rhs; rw [show k-1=2*(k/2) by omega]
      ring
    have hh := step_move k x (k-1) f
    rw [e,hc.mul] at hh
    exact add_right_cancel hh
  have hp : Cyclic 2 g := by
    intro x
    have e : (k-1)*(k-2) = 2 + 2*k*(k/2-1) := by
      have hh : k=2*(k/2-1)+3 := by omega
      generalize k/2-1 = r at hh ⊢
      rw [hh,show 2*r+3-1=2*r+2 by omega,show 2*r+3-2=2*r+1 by omega]
      ring
    have hh := h.mul (k-2) x
    rw [e,← add_assoc,hg.mul] at hh
    exact hh
  apply line_unit
  intro a _
  change |g a| ≤ 1
  rw [← hp.of_mod a]
  apply hv _ _ (by omega)
  have h1 := Nat.mul_le_mul_right (k-1) (show k-1 ≤ k by omega)
  omega

lemma opposite_sq (hc : Cyclic (2*k) f) (hs : Signs f) (a l : ℕ) :
    ap l f (a+k) k ^ 2 = ap l f a k ^ 2 := by
  have h1 (i : ℕ) : f (a+k+i*k) * f (a+i*k) = f (a+k) * f a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,show a+k+(i*k+k)=(a+i*k)+2*k by omega,hc _,
        show a+(i*k+k)=a+k+i*k by omega,mul_comm]
      exact ih
  have he : ap l f (a+k) k = f (a+k) * f a * ap l f a k := by
    unfold ap
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← h1 i,mul_assoc,← sq,hs.sq,mul_one]
  rw [he,mul_pow,mul_pow,hs.sq,hs.sq,one_mul,one_mul]

lemma double_last (hk : 3 ≤ k) (hc : Cyclic (2*k) f) (hs : Signs f)
    (hv : Avoids k f) :
    line (2*k) k f k ≤ (2*(k:ℤ)-4)*k^2+4 := by
  let u (a : ℕ) := ap k f a k ^ 2
  have h1 : (∑ a ∈ range 2, u a) ≤ 2 := by
    have h : (∑ a ∈ range 2, u a) ≤ ∑ _ ∈ range 2, (1:ℤ) := by
      apply sum_le_sum
      intro a ha
      rw [mem_range] at ha
      apply ap_sq_le_one
      apply hv _ _ (by omega)
      rw [mul_comm (k-1) k]
      omega
    simpa using h
  have h2 : (∑ a ∈ range (k-2), u (2+a)) ≤ ((k:ℤ)-2)*k^2 := by
    have h : (∑ a ∈ range (k-2), u (2+a)) ≤ ∑ _ ∈ range (k-2), (k:ℤ)^2 := by
      apply sum_le_sum
      intro a _
      have hh := step_le hs k (2+a) k
      rw [abs_le] at hh
      unfold u
      nlinarith
    simpa [Nat.cast_sub (show 2 ≤ k by omega)] using h
  have he : (∑ a ∈ range k, u a) =
      (∑ a ∈ range 2, u a) + ∑ a ∈ range (k-2), u (2+a) := by
    simpa only [show 2+(k-2)=k by omega] using sum_range_add u 2 (k-2)
  have h3 (a : ℕ) : u (k+a)=u a := by
    rw [add_comm]
    exact opposite_sq hc hs a k
  change (∑ a ∈ range (2*k), u a) ≤ _
  rw [two_mul k,sum_range_add]
  simp_rw [h3]
  linarith only [h1,h2,he]

end Erdos176.Period
