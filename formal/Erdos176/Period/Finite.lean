import Erdos176.Period.Classification

/-! The short-period classification for a finite, one-indexed word.
All hypotheses refer only to positions 1 through k(k−1)+2. -/
namespace Erdos176.Period
open Finset
variable {N T k : ℕ} {f : ℕ → ℤ}

def Repeats (N T : ℕ) (f : ℕ → ℤ) :=
  ∀ i : ℕ, 0 < i → i+T ≤ N → f (i+T)=f i

def extend (T : ℕ) (f : ℕ → ℤ) (i : ℕ) := f (i%T+1)

lemma cyc_extend (T : ℕ) (f : ℕ → ℤ) : Cyclic T (extend T f) := by
  intro i
  simp [extend]

lemma extend_eq (ht : 0 < T) (hr : Repeats N T f) (i : ℕ) (hi : i < N) :
    extend T f i = f (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i<T
    · simp [extend,Nat.mod_eq_of_lt h]
    have h1 := cyc_extend T f (i-T)
    rw [show i-T+T=i by omega] at h1
    rw [h1,ih _ (show i-T<i by omega) (by omega)]
    have h2 := hr (i-T+1) (by omega) (by omega)
    rw [show i-T+1+T=i+1 by omega] at h2
    exact h2.symm

lemma extend_sum (ht : 0 < T) (hr : Repeats N T f) (a d : ℕ)
    (he : a+(k-1)*d < N) : ap k (extend T f) a d = ap k f (a+1) d := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hh := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
  rw [extend_eq ht hr _ (by omega),show a+i*d+1=a+1+i*d by omega]

lemma avoids_iff (ht : 0 < T) (hr : Repeats (k*(k-1)+2) T f) :
    Avoids k (extend T f) ↔
    ¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k*(k-1)+2 ∧ 2 ≤ |ap k f a d| := by
  constructor
  · rintro h ⟨a,d,ha,hd,he,hv⟩
    have hu : a-1+(k-1)*d < k*(k-1)+2 := by omega
    have hh := h (a-1) d hd hu
    rw [extend_sum ht hr _ _ hu,show a-1+1=a by omega] at hh
    omega
  · intro hn a d hd he
    rw [extend_sum ht hr _ _ he]
    by_contra hb
    exact hn ⟨a+1,d,by omega,hd,by omega,by omega⟩

theorem finite_classification (hk : 7 ≤ k) (ho : k%2=1) (ht : 0 < T) (hu : T ≤ 2*k)
    (hs : ∀ i, 0 < i → i ≤ k*(k-1)+2 → f i ^ 2 = 1)
    (hr : Repeats (k*(k-1)+2) T f) :
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ k*(k-1)+2 ∧ 2 ≤ |ap k f a d|) ↔
    T=k+1 ∧ ∃ m : ℕ, T=2*2^m ∧
      ∀ i : ℕ, 0 < i → i+2^m ≤ k*(k-1)+2 → f (i+2^m) = -f i := by
  have hlen : 4*k ≤ k*(k-1)+2 := by
    have hh := Nat.mul_le_mul_left k (show 4 ≤ k-1 by omega)
    rw [mul_comm k 4] at hh
    omega
  have sign : Signs (extend T f) := by
    intro x
    have he := Nat.mod_lt x ht
    exact Cert.sign_of_sq (hs (x%T+1) (by omega) (by omega))
  rw [← avoids_iff ht hr,classify hk ho ht hu (cyc_extend T f) sign]
  constructor
  · rintro ⟨he,m,hm,ha⟩
    refine ⟨he,m,hm,?_⟩
    intro i hi hi'
    have h := ha (i-1)
    rw [extend_eq ht hr _ (by omega),extend_eq ht hr _ (by omega),
        show i-1+2^m+1=i+2^m by omega,show i-1+1=i by omega] at h
    exact h
  · rintro ⟨he,m,hm,ha⟩
    refine ⟨he,m,hm,?_⟩
    intro i
    have hp : Cyclic T (fun x => extend T f (x+2^m)) := by
      intro x
      dsimp
      rw [show x+T+2^m=x+2^m+T by omega]
      exact cyc_extend T f _
    have hx : extend T f (i%T+2^m)=extend T f (i+2^m) := hp.of_mod i
    have hi := Nat.mod_lt i ht
    rw [← hx,← (cyc_extend T f).of_mod i]
    rw [extend_eq ht hr _ (by omega),extend_eq ht hr _ (by omega),
        show i%T+2^m+1=i%T+1+2^m by omega]
    exact ha _ (by omega) (by omega)

end Erdos176.Period
#print axioms Erdos176.Period.finite_classification
