import Erdos176.Restore.Edges

/-! Apply the extra-step bound before reversing the order of summation. -/
namespace Erdos176.Restore
open Finset Four Stability Cycle Center
variable {k h i j r b L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

open Mirror

def paid (k i j : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  if missing k i P then
    if core k j (idx j (flipped k P)) then magnitude k i f (idx i P) else 0
  else 0

lemma sum_paid (hk : 1 ≤ k) (i j : ℕ) (f : ℕ → ℤ) :
    (∑ P ∈ field k, paid k i j f P) =
    ∑ b ∈ range (k+1), ∑ t ∈ range (height k i),
      ((validExtra k i j (Center.cell k i b t)).card:ℤ)*magnitude k i f (Center.cell k i b t) := by
  have he : (∑ u ∈ more k i,
        if core k j (idx j (flipped k (emit k i u))) then
          magnitude k i f (Center.cell k i u.1.1 u.1.2) else 0) =
      ∑ b ∈ range (k+1), ∑ t ∈ range (height k i),
        ((validExtra k i j (Center.cell k i b t)).card:ℤ)*magnitude k i f (Center.cell k i b t) := by
    rw [more,sum_sigma,sum_product]
    simp only [emit,flip_ray,← sum_filter,validExtra,sum_const,nsmul_eq_mul]
  rw [← he]
  unfold paid
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => emit k i u) ?_ ?_ ?_ ?_
  · rintro ⟨⟨b,t⟩,d⟩ h
    simp only [more,mem_sigma,mem_product,mem_range] at h
    have hx := cell_core h.1.1 h.1.2
    exact mem_filter.mpr ⟨ray_extra hk hx h.2,by
      simp only [missing,emit,idx_ray]
      exact ⟨hx,(mem_sdiff.mp h.2).2⟩⟩
  · rintro ⟨⟨b,t⟩,d⟩ h ⟨⟨c,v⟩,e⟩ h' he
    simp only [more,mem_sigma,mem_product,mem_range] at h h'
    have hc := congrArg (idx i) he
    simp only [emit,idx_ray] at hc
    have hb := congrArg (index k) hc
    rw [cell_index h.1.1,cell_index h'.1.1] at hb
    have hd : d=e := congrArg Prod.snd he
    subst c
    rw [cell_inj k i b hc,hd]
  · rintro ⟨a,d⟩ h
    obtain ⟨hP,hx,hd⟩ := mem_filter.mp h
    obtain ⟨b,hb,t,ht,he⟩ := core_cell hx
    refine ⟨⟨(b,t),d⟩,?_,?_⟩
    · simp only [more,mem_sigma,mem_product]
      have h' := mem_extra hP hd
      exact ⟨⟨hb,ht⟩,he ▸ h'⟩
    · simp [emit,ray,← he,idx]
  · intro u _
    simp only [emit,idx_ray]

lemma paid_le (hs : Period.Signs f) (hi : i≤j) (hj : 4*(j+1) ≤ k+1) :
    (∑ P ∈ field k, paid k i j f P) ≤ i*variance k i f := by
  have hk : 1 ≤ k := by omega
  rw [sum_paid hk,variance,mul_sum]
  refine sum_le_sum (fun b hb => ?_)
  rw [← mag_sum i f (mem_range.mp hb),mul_sum]
  refine sum_le_sum (fun t ht => ?_)
  have hc := count_extra hi hj (Center.cell k i b t)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (magnitude_nonneg hs _ _ _)

lemma remove (hs : Period.Signs f) (hk : 1 ≤ k) (i j : ℕ) {P : ℤ × ℤ} (hP : P ∈ field k) :
    test k j f P*test k i f (flipped k P) ≤ test k j f P*cropped k i f (flipped k P)
      + 2*(height k j:ℤ)*paid k i j f (flipped k P) := by
  by_cases hx : core k j (idx j P)
  · simpa only [paid,flipped_twice,if_pos hx,Mirror.loss] using Mirror.remove hs hk i j hP
  · simp [paid,flipped_twice,hx,test,selected]

theorem opposite (safe : Safe (k^2) k f) (hi : i ≤ j) (hj : 4*(j+1) ≤ k+1) :
    (∑ P ∈ field k, test k j f P*test k i f (flipped k P)) ≤
      (1+2*rim i)*(height k i:ℤ)*variance k j f + 2*i*(height k j:ℤ)*variance k i f := by
  have hk : 1 ≤ k := by omega
  have hh := sum_le_sum (s:=field k) (fun _ hP => remove safe.sign hk i j hP)
  rw [sum_add_distrib,← mul_sum,flip_sum hk] at hh
  have hu := mul_le_mul_of_nonneg_left (paid_le safe.sign hi hj)
    (show (0:ℤ) ≤ 2*(height k j:ℤ) by positivity)
  linarith only [hh,hu,crop_cross safe hi hj]

end Erdos176.Restore
