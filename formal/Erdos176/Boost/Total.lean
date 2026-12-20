import Erdos176.Boost.Triangles

/-! Exact summation of a triangular weight against the cubic diagonal. -/
namespace Erdos176.Boost
open Finset

def primitive (B d q y : ℤ) :=
  12*d^3*y^5 + y^4*(-45*B*d^2-15*d^3*q-30*d^3)
  + y^3*(60*B^2*d+60*B*d^2*q+90*B*d^2+30*d^3*q+20*d^3-20*d)
  + y^2*(-30*B^3-90*B^2*d*q-90*B^2*d-90*B*d^2*q-45*B*d^2+30*B-15*d^3*q+30*d*q+30*d)
  + y*(60*B^3*q+30*B^3+90*B^2*d*q+30*B^2*d+30*B*d^2*q-60*B*q-30*B-2*d^3-30*d*q-10*d)

lemma primitive_step (B d q y : ℤ) : primitive B d q (y+1) - primitive B d q y =
    60*(q-y)*((B-d*y)^3-(B-d*y)) := by
  unfold primitive
  ring

lemma exact_mass (B d q : ℕ) (hq : 1 ≤ q) (hb : q ≤ B) (hd : d*q ≤ B) :
    360*(mass B d q + q*diagonal B) = primitive B d q q := by
  have he : mass B d q + q*diagonal B = ∑ x ∈ box B, tw B d q x := by
    rw [mass,← zero_mass B d (by omega),mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : x.2=0
    · simp [active,tw,tri,h,mul_comm]
    simp [active,h]
  rw [he,box,sum_product,sum_comm]
  have hr : ∑ r ∈ range B, ∑ a ∈ range B, tw B d q (a,r) =
      ∑ r ∈ range q, ∑ a ∈ range B, tw B d q (a,r) := by
    symm
    apply sum_subset (range_mono hb)
    intro r _ hg
    have hu : q ≤ r := by simpa using hg
    simp [tw,tri,Nat.sub_eq_zero_of_le hu]
  rw [hr,mul_sum]
  let g (i : ℕ) := primitive B d q i
  have hs : ∀ r ∈ range q, 360*(∑ a ∈ range B, tw B d q (a,r)) = g (r+1)-g r := by
    intro r h
    have hq' := (mem_range.mp h).le
    have hb' := (Nat.mul_le_mul_left d hq').trans hd
    simp only [tw,tri,Nat.add_zero,← sum_mul,Nat.cast_sub hq',g,Nat.cast_succ,primitive_step]
    have hm := single_mass B d r
    simp only [Nat.cast_sub hb',Nat.cast_mul] at hm
    rw [← hm]
    ring
  rw [sum_congr rfl hs, sum_range_sub]
  change primitive B d q q - primitive B d q ((0:ℕ):ℤ) = _
  simp [primitive]

lemma mass_lower (B d q : ℕ) (hq : 1 ≤ q) (hb : q ≤ B) (hd : d*q ≤ B) :
    30*(B:ℤ)^3*q^2-30*(B:ℤ)^3*q-30*(B:ℤ)^2*d*q^3+
    15*(B:ℤ)*d^2*q^4-30*(B:ℤ)*q^2-3*(d:ℤ)^3*q^5 ≤ 360*mass B d q := by
  have he := exact_mass B d q hq hb hd
  unfold primitive at he
  have hu : (d:ℤ)*q ≤ B := by exact_mod_cast hd
  have hv : 1 ≤ (q:ℤ)^2 := by
    have h1 : (1:ℤ) ≤ q := by omega
    nlinarith
  have h1 := mul_nonneg (show 0 ≤ 2*(B:ℤ)-(d:ℤ)*q by omega)
    (show 0 ≤ 15*(B:ℤ)*d*q by positivity)
  have h2 := mul_nonneg (sub_nonneg.mpr hv)
    (show 0 ≤ 5*(d:ℤ)^3*q+10*d*q by positivity)
  have h3 : 0 ≤ 30*(B:ℤ)*q+3*(d:ℤ)^3*q := by positivity
  linarith only [he,h1,h2,h3,congrArg (fun z : ℤ => (q:ℤ)*z) (diag_mass B)]

end Erdos176.Boost
