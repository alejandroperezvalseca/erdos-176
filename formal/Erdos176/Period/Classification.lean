import Erdos176.Period.Balance

/-! Classification on an interval of length k(k−1)+2 for all periods T ≤ 2k.
Here Avoids uses positions numbered from 0, with global periodicity. -/
namespace Erdos176.Period
open Finset
variable {T k h : ℕ} {f : ℕ → ℤ}

lemma Anti.period (hf : Anti h f) : Cyclic (2*h) f := by
  intro x
  rw [two_mul,← add_assoc,hf _,hf _,neg_neg]

lemma Anti.odd_step (hf : Anti h f) (a d : ℕ) (ho : d%2 = 1) :
    ap (2*h) f a d = 0 := by
  have he : ap h f (a+h*d) d = -ap h f a d := by
    unfold ap
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have hu : h*d = h+2*h*(d/2) := by
      conv => lhs; rhs; rw [show d=2*(d/2)+1 by omega]
      ring
    rw [hu,show a+(h+2*h*(d/2))+i*d=(a+i*d+h)+2*h*(d/2) by omega,
      hf.period.mul,hf _]
  rw [Mersenne.split_sum,he,add_neg_cancel]

theorem balanced_of_anti (m : ℕ) (hf : Anti (2^m) f) : Balanced (2*2^m) f := by
  induction m generalizing f with
  | zero =>
    intro a d hd hu
    simp only [pow_zero,mul_one] at hu
    exact hf.odd_step _ _ (by omega)
  | succ m ih =>
    rw [pow_succ'] at hf ⊢
    intro a d hd hu
    by_cases ho : d%2=1
    · exact hf.odd_step _ _ ho
    have hh (x : ℕ) : ap (2*2^m) f x d = 0 := by
      let g (i : ℕ) := f (x+2*i)
      have hg : Anti (2^m) g := by
        intro i
        unfold g
        rw [mul_add,← add_assoc,hf _]
      have h := ih hg 0 (d/2) (by omega) (by omega)
      rw [← h]
      apply sum_congr rfl
      intro i _
      unfold g
      rw [zero_add,show i*d=2*(i*(d/2)) by
        conv => lhs; rhs; rw [show d=2*(d/2) by omega]
        ring]
    rw [Mersenne.split_sum,hh,hh,zero_add]

lemma avoids_of_balanced (hk : 3 ≤ k) (hs : Signs f) (hb : Balanced (k+1) f) :
    Avoids k f := by
  intro a d hd he
  have hu : d < k+1 := by
    by_contra hb'
    have h := Nat.mul_le_mul_left (k-1) (le_of_not_gt hb')
    rw [mul_add,mul_one,mul_comm (k-1) k] at h
    omega
  have h := hb a d hd hu
  unfold ap at h ⊢
  rw [sum_range_succ] at h
  rw [abs_le]
  have := hs (a+k*d)
  omega

/-- Among short periods, exactly the antipodal words of dyadic period k+1
avoid the threshold on the proposed interval. -/
theorem classify (hk : 7 ≤ k) (ho : k%2=1) (ht : 0 < T) (hu : T ≤ 2*k)
    (hc : Cyclic T f) (hs : Signs f) :
    Avoids k f ↔ T=k+1 ∧ ∃ m : ℕ, T=2*2^m ∧ Anti (2^m) f := by
  constructor
  · intro hv
    have he := size hk ho ht hu hc hs hv
    subst T
    have hb := balanced_of_avoids hk hc hs hv
    obtain ⟨m,hm⟩ := power ht hc hs hb
    cases m with
    | zero => rw [pow_zero] at hm;omega
    | succ m =>
      rw [pow_succ'] at hm
      refine ⟨rfl,m,hm,?_⟩
      rw [hm] at hc hb
      exact antipodal (by positivity) hc hb
  · rintro ⟨rfl,m,hm,ha⟩
    apply avoids_of_balanced (by omega) hs
    rw [hm]
    exact balanced_of_anti m ha

/-- Existence version. The witnessing sequence can be chosen to be striped. -/
theorem exists_short (hk : 7 ≤ k) (ho : k%2=1) :
    (∃ (T : ℕ) (f : ℕ → ℤ), 0 < T ∧ T ≤ 2*k ∧ Cyclic T f ∧ Signs f ∧ Avoids k f)
    ↔ ∃ m : ℕ, k+1=2*2^m := by
  constructor
  · rintro ⟨T,f,ht,hu,hc,hs,hv⟩
    obtain ⟨he,m,hm,_⟩ := (classify hk ho ht hu hc hs).mp hv
    exact ⟨m,he.symm.trans hm⟩
  · rintro ⟨m,hm⟩
    let g := Mersenne.stripe (2^m)
    have ha : Anti (2^m) g := by
      intro a
      simpa only [mul_one] using Mersenne.stripe_flip (2^m) a 1 (by positivity) (by decide)
    have hs : Signs g := by
      intro a
      unfold g Mersenne.stripe
      split <;> simp
    refine ⟨2*2^m,g,by positivity,by omega,ha.period,hs,?_⟩
    exact (classify hk ho (by positivity) (by omega) ha.period hs).mpr
      ⟨hm.symm,m,rfl,ha⟩

end Erdos176.Period
#print axioms Erdos176.Period.classify
#print axioms Erdos176.Period.exists_short
