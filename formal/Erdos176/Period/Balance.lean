import Erdos176.Period.Size

/-! A cycle with period k+1 avoiding discrepancy two has vanishing full sums
in every nonzero direction. Repeated halving forces a power of two. -/
namespace Erdos176.Period
open Finset
variable {T k : ℕ} {f : ℕ → ℤ}

def Balanced (T : ℕ) (f : ℕ → ℤ) :=
  ∀ a d : ℕ, 0 < d → d < T → ap T f a d = 0

def Anti (h : ℕ) (f : ℕ → ℤ) := ∀ a, f (a+h) = -f a

lemma every_start (hk : 7 ≤ k) (hc : Cyclic (k+1) f) (hv : Avoids k f)
    (a d : ℕ) (hd : 0 < d) (hu : d < k+1) : |ap k f a d| ≤ 1 := by
  have hh (x e : ℕ) (h0 : 0 < e) (h1 : e+2 ≤ k) : |ap k f x e| ≤ 1 := by
    have h2 : ap k f (x%(k+1)) e = ap k f x e := (hc.ap k e).of_mod _
    rw [← h2]
    apply hv _ _ h0
    have h3 := Nat.mul_le_mul_left (k-1) h1
    rw [mul_add,mul_comm (k-1) k] at h3
    have : x%(k+1) < k+1 := Nat.mod_lt _ (by omega)
    omega
  by_cases h : d+2 ≤ k
  · exact hh _ d hd h
  have hr := reverse_ap hc a d (k+1-d) (by omega) (k-1)
  rw [Nat.sub_add_cancel (by omega)] at hr
  rw [← hr]
  exact hh _ _ (by omega) (by omega)

lemma full_cycle (hc : Cyclic T f) (d : ℕ) : Cyclic d (fun x => ap T f x d) := by
  intro x
  have h := step_move T x d f
  rw [hc.mul] at h
  exact add_right_cancel h

lemma balanced_of_avoids (hk : 7 ≤ k) (hc : Cyclic (k+1) f) (hs : Signs f)
    (hv : Avoids k f) : Balanced (k+1) f := by
  intro a d hd hu
  let A := ap (k+1) f a d
  have h1 (i : ℕ) : A = f (a+i*d) + ap k f (a+i*d+d) d := by
    have h := (full_cycle hc d).mul i a
    rw [mul_comm d i] at h
    unfold A
    rw [← h]
    unfold ap
    rw [sum_range_succ']
    have hh (j : ℕ) : a+i*d+(j+1)*d=a+i*d+d+j*d := by ring
    simp only [hh,zero_mul,add_zero,add_comm]
  by_contra hb
  have h2 : A ≠ 0 := hb
  have h3 (i : ℕ) : f (a+i*d) = f a := by
    have ha := every_start hk hc hv (a+i*d+d) d hd hu
    have ha' := every_start hk hc hv (a+d) d hd hu
    rw [abs_le] at ha ha'
    have h := h1 i
    have h' := h1 0
    simp only [zero_mul,add_zero] at h'
    have ha1 := hs (a+i*d)
    have ha2 := hs a
    omega
  have h := every_start hk hc hv a d hd hu
  simp only [ap,h3,sum_const,card_range,nsmul_eq_mul] at h
  rw [abs_le] at h
  rcases hs a with h4|h4 <;> rw [h4] at h <;> simp only [mul_neg,mul_one] at h <;> omega

lemma sum_parity (hs : Signs f) (l a d : ℕ) :
    ap l f a d % 2 = (l:ℤ)%2 := by
  induction l with
  | zero => simp [ap]
  | succ l ih =>
    unfold ap at ih ⊢
    rw [sum_range_succ]
    have := hs (a+l*d)
    omega

lemma halve {h : ℕ} (hc : Cyclic (2*h) f) (hb : Balanced (2*h) f) :
    Cyclic h (fun x => f (2*x)) ∧ Balanced h (fun x => f (2*x)) := by
  constructor
  · intro x
    dsimp
    rw [mul_add,hc _]
  intro a d hd hu
  have hz := hb (2*a) (2*d) (by omega) (by omega)
  rw [Mersenne.split_sum,show h*(2*d)=2*h*d by ring] at hz
  have hx : ap h f (2*a+2*h*d) (2*d) = ap h f (2*a) (2*d) :=
    (hc.ap _ _).mul _ _
  rw [hx] at hz
  have h0 : ap h f (2*a) (2*d)=0 := by omega
  rw [← h0]
  apply sum_congr rfl
  intro i _
  dsimp
  congr 1
  ring

theorem power (ht : 0 < T) (hc : Cyclic T f) (hs : Signs f) (hb : Balanced T f) :
    ∃ m : ℕ, T=2^m := by
  induction T using Nat.strong_induction_on generalizing f with
  | h T ih =>
    by_cases h : T=1
    · exact ⟨0,by simp [h]⟩
    have hp := sum_parity hs T 0 1
    rw [hb 0 1 (by decide) (by omega)] at hp
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, T=2*r := ⟨T/2,by omega⟩
    obtain ⟨hc',hb'⟩ := halve hc hb
    obtain ⟨m,hm⟩ := ih r (by omega) (by omega) hc' (fun x => hs _) hb'
    exact ⟨m+1,by rw [pow_succ',hm]⟩

lemma antipodal {h : ℕ} (hh : 0 < h) (hc : Cyclic (2*h) f)
    (hb : Balanced (2*h) f) : Anti h f := by
  intro a
  have hp (m : ℕ) : ap (2*m) f a h = m * (f a + f (a+h)) := by
    induction m with
    | zero => simp [ap]
    | succ m ih =>
      unfold ap at ih ⊢
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih]
      rw [show a+(2*m+1)*h=(a+h)+2*h*m by ring,
        show a+2*m*h=a+2*h*m by ring,hc.mul,hc.mul]
      push_cast
      ring
  have h0 := hb a h hh (by omega)
  rw [hp] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left (show (h:ℤ) ≠ 0 by omega)
  omega

end Erdos176.Period
