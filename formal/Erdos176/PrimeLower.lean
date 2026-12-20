import Erdos176.Mersenne

/-! The known lower bound p(p−1)+2 for every odd prime. The witness is the
one used by the numerical checks for 19 and 23. This proof is symbolic. -/
namespace Erdos176
open Finset

namespace PrimeLower
variable {p a d : ℕ}

lemma odd (hp : Nat.Prime p) (h : 3 ≤ p) : p%2 = 1 := by
  by_contra hb
  have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hp).mp h2 with h1|h1 <;> omega

/-- Distinct terms occupy distinct columns modulo the prime. -/
lemma different (hp : Nat.Prime p) (hd : 0 < d) (hu : d < p)
    (a i j : ℕ) (hij : i < j) (hj : j < p) :
    (a+i*d)%p ≠ (a+j*d)%p := by
  intro he
  have h1 := Nat.div_add_mod (a+i*d) p
  have h2 := Nat.div_add_mod (a+j*d) p
  have hm := Nat.mul_le_mul_right d hij.le
  have hv : p ∣ (j-i)*d := by
    refine ⟨(a+j*d)/p-(a+i*d)/p,?_⟩
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  rcases hp.dvd_or_dvd hv with h|h
  · have := Nat.le_of_dvd (show 0 < j-i by omega) h
    omega
  · exact (not_le_of_gt hu) (Nat.le_of_dvd hd h)

/-- The fixed columns sum to zero. The variable column can contribute any z. -/
def row (p : ℕ) (z : ℤ) (r : ℕ) := if r=0 then z else if r ≤ p/2 then 1 else -1

lemma row_sum (ho : p%2=1) (z : ℤ) : (∑ i ∈ range p, row p z i) = z := by
  let m := p/2
  have h1 : (∑ i ∈ range m, row p z (i+1)) = (m:ℤ) := by
    have e : (∑ i ∈ range m, row p z (i+1)) = ∑ _ ∈ range m, (1:ℤ) := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      rw [row,if_neg (Nat.succ_ne_zero i),if_pos (show i+1 ≤ p/2 from hh)]
    simpa using e
  have h2 : (∑ i ∈ range m, row p z (m+i+1)) = -(m:ℤ) := by
    have e : (∑ i ∈ range m, row p z (m+i+1)) = ∑ _ ∈ range m, (-1:ℤ) := by
      apply sum_congr rfl
      intro i _
      rw [row,if_neg (Nat.succ_ne_zero (m+i)),
        if_neg (show ¬m+i+1 ≤ p/2 by unfold m;omega)]
    simpa using e
  have he : p=m+m+1 := by unfold m;omega
  conv => lhs; arg 1; rw [he]
  rw [sum_range_succ',sum_range_add,h1,h2]
  simp [row]

lemma small (hp : Nat.Prime p) (ho : p%2=1) (ha : 0 < a) (hd : 0 < d)
    (hu : d < p) : |ap p (witness p) a d| = 1 := by
  let c (i : ℕ) := (a-1+i*d)%p
  have hi : Set.InjOn c ↑(range p) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (different hp hd hu (a-1) i j h (mem_range.mp hj) he).elim
    · exact h
    · exact (different hp hd hu (a-1) j i h (mem_range.mp hi) he.symm).elim
  have he : (range p).image c = range p := by
    apply eq_of_subset_of_card_le _ (le_of_eq (card_image_of_injOn hi).symm)
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have he0 : 0 ∈ (range p).image c := by rw [he];exact mem_range.mpr hp.pos
  obtain ⟨j,hj,h0⟩ := mem_image.mp he0
  let z := witness p (a+j*d)
  have hx : ap p (witness p) a d = ∑ i ∈ range p, row p z (c i) := by
    apply sum_congr rfl
    intro i h
    by_cases h1 : c i=0
    · have h2 : i=j := hi h hj (h1.trans h0.symm)
      rw [h1,h2]
      simp [row,z]
    · have h2 : (a+i*d-1)%p=c i := by unfold c;rw [show a+i*d-1=a-1+i*d by omega]
      simp [row,witness,h2,h1]
  rw [hx,← sum_image hi,he,row_sum ho]
  unfold z witness
  split_ifs <;> decide

lemma column (hp : 0 < p) (ho : p%2=1) : ap p (witness p) 1 p = 1 := by
  let g (i : ℕ) : ℤ := if i%2=0 then 1 else -1
  have e (i : ℕ) : witness p (1+i*p) = g i := by
    unfold witness g
    rw [show 1+i*p-1=i*p by omega, Nat.mul_div_cancel i hp, Nat.mul_mod_left]
    simp
  have z (m : ℕ) : (∑ i ∈ range (2*m), g i) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih]
      unfold g
      split_ifs <;> omega
  simp only [ap,e]
  conv => lhs; arg 1; rw [show p=2*(p/2)+1 by omega]
  rw [sum_range_succ,z]
  simp [g]

end PrimeLower

theorem prime_lower (p n : ℕ) (hp : Nat.Prime p) (hk : 3 ≤ p)
    (hn : n < p*(p-1)+2) : ¬ ForcesTwo n p := by
  intro hf
  have hw : ∀ i, 0 < i → i ≤ n → witness p i ^ 2 = 1 := by
    intro i _ _
    unfold witness
    split_ifs <;> decide
  obtain ⟨a,d,ha,hd,he,h⟩ := hf _ hw
  have ho := PrimeLower.odd hp hk
  by_cases hu : d < p
  · rw [PrimeLower.small hp ho ha hd hu] at h
    omega
  rw [mul_comm p (p-1)] at hn
  have h1 := Nat.mul_le_mul_left (p-1) (le_of_not_gt hu)
  have h2 : d=p := by
    by_contra hb
    have h3 := Nat.mul_le_mul_left (p-1) (show p+1 ≤ d by omega)
    rw [Nat.mul_succ] at h3
    omega
  rw [show a=1 by omega,h2,PrimeLower.column hp.pos ho] at h
  exact (by decide : ¬ (2:ℤ) ≤ |1|) h

end Erdos176
#print axioms Erdos176.prime_lower
