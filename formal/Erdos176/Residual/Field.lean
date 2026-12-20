import Erdos176.Center.Products
import Erdos176.Stability.Energy

/-!
Symmetric functions on directed progressions can also be summed on
positive steps. The factors of two will be important for the norm.
-/
namespace Erdos176.Residual
open Finset Four Stability Cycle Center
variable {k h i j L M : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

lemma twice (hk : 1 ≤ k) (F : ℤ × ℤ → ℤ)
    (hs : ∀ P, F (flipped k P) = F P) :
    (∑ P ∈ field k, F P) =
      2*∑ P ∈ (field k).filter (fun z => 0<z.2), F P := by
  have he : (∑ P ∈ (field k).filter (fun z => 0<z.2), F P)=
      (∑ P ∈ (field k).filter (fun z => ¬0<z.2), F P) := by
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
      exact (hs P).symm
  rw [two_mul]
  conv => rhs;rhs;rw [he]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma directed (hk : 1 ≤ k) (F : ℤ × ℤ → ℤ)
    (hs : ∀ P, F (flipped k P) = F P) :
    (∑ P ∈ field k, F P) = 2*Stability.total k (fun a d => F (a,d)) := by
  rw [twice hk F hs,Stability.total]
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
    rfl

def raw (i : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) := atIdx f (idx i P)

def pair (k i : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) := raw i f P + raw (k-i) f P

lemma raw_nat (a d i : ℕ) : raw i f (a,d) = slot f i a d := by
  change atIdx f ((a:ℤ)+i*d) = _
  rw [atIdx,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
  rfl

lemma pair_nat (k i a d : ℕ) : pair k i f (a,d) = ends k f i a d := by
  rw [pair,raw_nat,raw_nat,ends]

lemma pair_flip (hi : i ≤ k) (P : ℤ × ℤ) : pair k i f (flipped k P) = pair k i f P := by
  have he (r : ℕ) (hr : r ≤ k) : idx r (flipped k P) = idx (k-r) P := by
    simp only [idx,flipped,Nat.cast_sub hr]
    ring
  simp only [pair,raw,he _ hi,he _ (Nat.sub_le k i),Nat.sub_sub_self hi,add_comm]

lemma pair_corr (hk : 1 ≤ k) (hi : i ≤ k) :
    (∑ P ∈ field k, zsum k f P * pair k i f P) = 2*drift k f i := by
  rw [directed hk (fun P => zsum k f P * pair k i f P) (fun P => by
    dsimp only
    rw [pair_flip hi]; simp only [zsum,flipped,reverse_window])]
  simp only [z_of_nat,pair_nat,ends,mul_add,total_add,drift,dotZ]

lemma pair_pair (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    (∑ P ∈ field k, pair k i f P * pair k j f P) =
    2*(twin k f i j + twin k f i (k-j)) := by
  rw [directed hk (fun P => pair k i f P * pair k j f P) (fun P => by
    dsimp only
    rw [pair_flip hi,pair_flip hj])]
  simp only [pair_nat,expand_pair k i j hj f]

end Erdos176.Residual
