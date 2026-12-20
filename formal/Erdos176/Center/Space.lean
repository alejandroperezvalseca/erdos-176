import Erdos176.Center.Pair
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Use both orientations of every (k+1)-term arithmetic progression. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {P : ℤ × ℤ} {x d : ℤ}

def field (k : ℕ) :=
  ((Ico 0 ((k:ℤ)^2)) ×ˢ (Ioo (-(k:ℤ)) k)).filter (fun z : ℤ × ℤ =>
    z.2 ≠ 0 ∧ 0 ≤ z.1+k*z.2 ∧ z.1+k*z.2 < (k:ℤ)^2)

lemma mem_field (hk : 1 ≤ k) :
    P ∈ field k ↔ inside k P.1 ∧ P.2 ∈ used k P.1 := by
  rw [mem_used hk,field,mem_filter,mem_product,mem_Ico,mem_Ioo]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,extent hk h.1 h.2.2⟩,h.2⟩

def flipped (k : ℕ) (P : ℤ × ℤ) := (P.1+(k:ℤ)*P.2,-P.2)
def zsum (k : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) := window k f P.1 P.2

lemma flipped_twice (k : ℕ) (P : ℤ × ℤ) : flipped k (flipped k P)=P := by
  simp [flipped]

lemma flipped_in (hk : 1 ≤ k) (hP : P ∈ field k) : flipped k P ∈ field k := by
  rw [mem_field hk,mem_used hk] at hP ⊢
  simp only [flipped,mul_neg,add_neg_cancel_right,neg_ne_zero]
  exact ⟨hP.2.2,hP.2.1,hP.1⟩

lemma both_ways (hk : 1 ≤ k) (f : ℕ → ℤ) :
    (∑ P ∈ field k, zsum k f P^2) =
      2*∑ P ∈ (field k).filter (fun z => 0<z.2), zsum k f P^2 := by
  have he : (∑ P ∈ (field k).filter (fun z => 0<z.2), zsum k f P^2)=
      (∑ P ∈ (field k).filter (fun z => ¬0<z.2), zsum k f P^2) := by
    refine sum_bij' (fun P _ => flipped k P) (fun P _ => flipped k P) ?_ ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨hh,h⟩ := mem_filter.mp hP
      exact mem_filter.mpr ⟨flipped_in hk hh,show ¬0< -P.2 by omega⟩
    · intro P hP
      obtain ⟨hh,h⟩ := mem_filter.mp hP
      have hn := ((mem_used hk).mp ((mem_field hk).mp hh).2).1
      exact mem_filter.mpr ⟨flipped_in hk hh,show 0< -P.2 by omega⟩
    · exact fun P _ => flipped_twice k P
    · exact fun P _ => flipped_twice k P
    · intro P _
      simp only [zsum,flipped,reverse_window]
  rw [two_mul]
  conv => rhs;rhs;rw [he]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma z_of_nat (k a d : ℕ) (f : ℕ → ℤ) : zsum k f (a,d)=ap (k+1) f a d := by
  unfold zsum window ap
  apply sum_congr rfl
  intro t _
  change atIdx f ((a:ℤ)+t*d) = _
  rw [atIdx,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]

lemma energy (hk : 1 ≤ k) (f : ℕ → ℤ) :
    (∑ P ∈ field k, zsum k f P^2) = 2*budget k f := by
  rw [both_ways hk,budget,Stability.total]
  congr 1
  symm
  rw [sum_sigma' (σ:=fun _ : ℕ => ℕ)]
  refine sum_bij (fun u _ => ((u.2:ℤ),((u.1+1:ℕ):ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨t,a⟩ h
    simp only [mem_sigma,mem_range] at h
    have hh := Stability.width_eq (d:=t+1) (k:=k) (by omega)
    have hu : a+k*(t+1)<k^2 := by omega
    have he : 0 ≤ (a:ℤ) ∧ (a:ℤ)+k*↑(t+1:ℕ)<(k:ℤ)^2 := by exact_mod_cast And.intro (Nat.zero_le a) hu
    simp only [mem_filter,mem_field hk,mem_used hk,inside]
    exact ⟨⟨⟨by omega,by exact_mod_cast (show a<k^2 by omega)⟩,by omega,by positivity,he.2⟩,by omega⟩
  · rintro ⟨t,a⟩ _ ⟨s,b⟩ _ h
    simp only [Prod.mk.injEq,Nat.cast_inj] at h
    rw [h.1,show t=s by omega]
  · rintro ⟨x,d⟩ h
    simp only [mem_filter,mem_field hk,mem_used hk] at h
    have hd := extent hk h.1.1 h.1.2.2
    have hu := h.1.2.2.2
    have hx : (x.toNat:ℤ)=x := Int.toNat_of_nonneg h.1.1.1
    have he : ((d.toNat-1+1:ℕ):ℤ)=d := by omega
    have hn : x.toNat+k*(d.toNat-1+1)<k^2 := by
      have h' : (x.toNat:ℤ)+k*↑(d.toNat-1+1:ℕ)<(k:ℤ)^2 := by rw [he,hx];exact hu
      exact_mod_cast h'
    have hw := Stability.width_eq (k:=k) (d:=d.toNat-1+1) (by omega)
    refine ⟨⟨d.toNat-1,x.toNat⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range]
      omega
    · exact Prod.ext hx he
  · rintro ⟨t,a⟩ _
    exact congrArg (·^2) (z_of_nat _ _ _ _).symm

end Erdos176.Center
