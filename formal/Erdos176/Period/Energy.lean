import Erdos176.Mersenne

/-! The second moment on a full cycle. Every cross term is a sum of squares
divided by the period, without a coprimality assumption. Indices start at 0. -/
namespace Erdos176.Period
open Finset

def Cyclic (T : ℕ) (f : ℕ → ℤ) := ∀ x, f (x+T) = f x

def Signs (f : ℕ → ℤ) := ∀ x, f x = 1 ∨ f x = -1

def Avoids (k : ℕ) (f : ℕ → ℤ) :=
  ∀ a d : ℕ, 0 < d → a+(k-1)*d < k*(k-1)+2 → |ap k f a d| ≤ 1

variable {T : ℕ} {f : ℕ → ℤ}

lemma Signs.sq (hs : Signs f) (x : ℕ) : f x ^ 2 = 1 := by
  rcases hs x with h|h <;> rw [h] <;> decide

lemma Cyclic.mul (hc : Cyclic T f) (m x : ℕ) : f (x+T*m) = f x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← add_assoc,hc _,ih]

lemma Cyclic.of_mod (hc : Cyclic T f) (x : ℕ) : f (x%T) = f x := by
  have h := hc.mul (x/T) (x%T)
  rw [Nat.mod_add_div] at h
  exact h.symm

lemma Cyclic.shift (hc : Cyclic T f) (c : ℕ) :
    (∑ a ∈ range T, f (a+c)) = ∑ a ∈ range T, f a := by
  have h := sum_range_add f c T
  rw [add_comm c T,sum_range_add f T c] at h
  simp only [add_comm T _,add_comm c _,hc _] at h
  exact add_left_cancel (show (∑ a ∈ range c, f a) + (∑ a ∈ range T, f (a+c)) =
    (∑ a ∈ range c, f a) + (∑ a ∈ range T, f a) by linarith)

lemma Cyclic.ap (hc : Cyclic T f) (k d : ℕ) :
    Cyclic T (fun x => Erdos176.ap k f x d) := by
  intro x
  apply sum_congr rfl
  intro i _
  rw [show x+T+i*d=x+i*d+T by omega,hc _]

lemma orbit_nonneg (ht : 0 < T) (hc : Cyclic T f) (b : ℕ) :
    0 ≤ ∑ a ∈ range T, ∑ d ∈ range T, f a * f (a+b*d) := by
  let g (a : ℕ) := ∑ d ∈ range T, f (a+b*d)
  have hg : Cyclic T g := by
    intro x
    apply sum_congr rfl
    intro d _
    rw [show x+T+b*d=x+b*d+T by omega,hc _]
  have hi (a u : ℕ) : g (a+b*u) = g a := by
    have hh : Cyclic T (fun d => f (a+b*d)) := by
      intro d
      dsimp
      rw [mul_add,← add_assoc,mul_comm b T,hc.mul]
    unfold g
    rw [← hh.shift u]
    apply sum_congr rfl
    intro d _
    dsimp
    congr 1
    ring
  have hp : Cyclic T (fun a => f a * g a) := by intro x; simp [hc _,hg _]
  have he : (∑ a ∈ range T, g a ^ 2) =
      (T:ℤ) * (∑ a ∈ range T, f a * g a) := by
    have e (a : ℕ) : g a ^ 2 = ∑ d ∈ range T, f (a+b*d) * g a := by
      rw [sq,← sum_mul]
    simp_rw [e]
    rw [sum_comm]
    have h (d : ℕ) : (∑ a ∈ range T, f (a+b*d) * g a) =
        ∑ a ∈ range T, f a * g a := by
      simpa only [hi] using hp.shift (b*d)
    simp_rw [h]
    simp
  simp only [← mul_sum]
  change 0 ≤ ∑ a ∈ range T, f a * g a
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < T by omega)
  rw [← he]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma pair_nonneg (ht : 0 < T) (hc : Cyclic T f) (i j : ℕ) (hij : i ≤ j) :
    0 ≤ ∑ d ∈ range T, ∑ a ∈ range T, f (a+i*d) * f (a+j*d) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij
  have h (d : ℕ) :
      (∑ a ∈ range T, f (a+i*d)*f (a+(i+b)*d)) =
      ∑ a ∈ range T, f a * f (a+b*d) := by
    have hp : Cyclic T (fun a => f a * f (a+b*d)) := by
      intro x
      dsimp
      rw [show x+T+b*d=x+b*d+T by omega,hc _,hc _]
    simpa only [add_mul,add_assoc] using hp.shift (i*d)
  simp_rw [h]
  rw [sum_comm]
  exact orbit_nonneg ht hc b

def line (T k : ℕ) (f : ℕ → ℤ) (d : ℕ) := ∑ a ∈ range T, ap k f a d ^ 2
def energy (T k : ℕ) (f : ℕ → ℤ) := ∑ d ∈ range T, line T k f d

lemma energy_lower (ht : 0 < T) (hc : Cyclic T f) (hs : Signs f) (k : ℕ) :
    (k:ℤ)*T^2 ≤ energy T k f := by
  induction k with
  | zero => simp [energy,line,ap]
  | succ k ih =>
    have hp : 0 ≤ ∑ d ∈ range T, ∑ a ∈ range T, ap k f a d * f (a+k*d) := by
      simp only [ap,sum_mul]
      simp_rw [show ∀ d, (∑ a ∈ range T, ∑ i ∈ range k, f (a+i*d)*f (a+k*d)) =
        ∑ i ∈ range k, ∑ a ∈ range T, f (a+i*d)*f (a+k*d) from fun _ => sum_comm]
      rw [sum_comm]
      exact sum_nonneg fun i hi => pair_nonneg ht hc i k (mem_range.mp hi).le
    have he (d a : ℕ) : ap (k+1) f a d ^ 2 =
        ap k f a d ^ 2 + 2*(ap k f a d*f (a+k*d)) + 1 := by
      rw [ap,sum_range_succ,add_sq,hs.sq]
      unfold ap
      ring
    simp only [energy,line,he,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at ih ⊢
    push_cast
    linarith only [ih,hp]

end Erdos176.Period
