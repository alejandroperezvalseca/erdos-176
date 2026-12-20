import Erdos176.Period.Energy

/-! Relate the finite interval to sums over one period. The last two possible
steps may not have representatives for every starting residue. -/
namespace Erdos176.Period
open Finset
variable {T k : ℕ} {f : ℕ → ℤ}

lemma step_le (hs : Signs f) (l a d : ℕ) : |ap l f a d| ≤ (l:ℤ) := by
  induction l with
  | zero => simp [ap]
  | succ l ih =>
    rw [ap,sum_range_succ]
    unfold ap at ih
    rw [abs_le] at ih ⊢
    rcases hs (a+l*d) with h|h <;> rw [h] <;> omega

lemma step_move (k a d : ℕ) (f : ℕ → ℤ) :
    ap k f (a+d) d + f a = ap k f a d + f (a+k*d) := by
  have he := sum_range_succ' (fun i => f (a+i*d)) k
  rw [sum_range_succ] at he
  unfold ap
  have hh (i : ℕ) : a+(i+1)*d=a+d+i*d := by ring
  simpa only [hh,zero_mul,add_zero] using he.symm

lemma too_short (hk : 2 ≤ k) (ht : 0 < T) (hc : Cyclic T f) (hs : Signs f)
    (hv : Avoids k f) : k < T := by
  by_contra hb
  have he : 0+(k-1)*T < k*(k-1)+2 := by
    have := Nat.mul_le_mul_left (k-1) (le_of_not_gt hb)
    rw [mul_comm (k-1) k] at this
    omega
  have h := hv 0 T ht he
  have h1 (i : ℕ) : f (0+i*T) = f 0 := by rw [mul_comm i T,hc.mul]
  simp only [ap,h1,sum_const,card_range,nsmul_eq_mul] at h
  rw [abs_le] at h
  rcases hs 0 with h2|h2 <;> rw [h2] at h <;> simp only [mul_neg,mul_one] at h <;> omega

lemma reverse_ap (hc : Cyclic T f) (a d e : ℕ) (he : d+e=T) (l : ℕ) :
    ap (l+1) f (a+l*d) e = ap (l+1) f a d := by
  induction l with
  | zero => simp [ap]
  | succ l ih =>
    have h : ap (l+1) f (a+(l+1)*d+e) e = ap (l+1) f (a+l*d) e := by
      rw [show a+(l+1)*d+e=(a+l*d)+T by rw [Nat.succ_mul];omega]
      exact hc.ap _ _ _
    have h1 := step_move (l+1) (a+(l+1)*d) e f
    rw [h,ih] at h1
    unfold ap at h1 ⊢
    rw [sum_range_succ _ (l+1),sum_range_succ _ (l+1)]
    exact h1.symm

lemma reverse_line (hk : 0 < k) (hc : Cyclic T f) (d e : ℕ) (he : d+e=T) :
    line T k f e = line T k f d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hc' : Cyclic T (fun a => ap (l+1) f a e ^ 2) := by
    intro x
    dsimp
    rw [show ap (l+1) f (x+T) e = ap (l+1) f x e from hc.ap _ _ _]
  unfold line
  rw [← hc'.shift (l*d)]
  simp only [reverse_ap hc _ d e he]

lemma ap_sq_le_one {z : ℤ} (h : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [abs_le] at h
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with rfl|rfl|rfl <;> decide

lemma line_unit (T k d : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, a < T → |ap k f a d| ≤ 1) : line T k f d ≤ (T:ℤ) := by
  have he : line T k f d ≤ ∑ _ ∈ range T, (1:ℤ) :=
    sum_le_sum fun a ha => ap_sq_le_one (h a (mem_range.mp ha))
  simpa using he

lemma short_bound (hu : T ≤ 2*k) (hv : Avoids k f)
    (d : ℕ) (hd : 0 < d) (hd' : d+2 ≤ k) :
    line T k f d ≤ (T:ℤ) := by
  apply line_unit
  intro a ha
  apply hv a d hd
  have h := Nat.mul_le_mul_left (k-1) hd'
  rw [mul_add,mul_comm (k-1) k] at h
  omega

lemma end_bound (hk : 2 ≤ k) (hu : T ≤ 2*k) (hs : Signs f) (hv : Avoids k f) :
    line T k f (k-1) ≤ 9*(T:ℤ) := by
  have h1 (a : ℕ) (ha : a ≤ k) : |ap k f a (k-1)| ≤ 1 := by
    apply hv _ _ (by omega)
    rw [show k*(k-1)=(k-1)*(k-1)+(k-1) by
      conv => lhs; lhs; rw [show k=k-1+1 by omega]
      ring]
    omega
  have h2 (a : ℕ) (ha : a < T) : |ap k f a (k-1)| ≤ 3 := by
    by_cases h : a ≤ k
    · exact le_trans (h1 a h) (by decide)
    let b := a-(k-1)
    have hb : b ≤ k := by unfold b;omega
    have h3 := step_move k b (k-1) f
    rw [show b+(k-1)=a by unfold b;omega] at h3
    have h4 := h1 b hb
    rw [abs_le] at h4 ⊢
    have h5 := hs b
    have h6 := hs (b+k*(k-1))
    omega
  have he : line T k f (k-1) ≤ ∑ _ ∈ range T, (9:ℤ) := by
    apply sum_le_sum
    intro a ha
    have h := h2 a (mem_range.mp ha)
    rw [abs_le] at h
    nlinarith
  simpa [mul_comm] using he

end Erdos176.Period
