import Erdos176.Mirror.Rim
import Erdos176.Center.Squares

/-! A sum over the omitted steps, with the position held fixed. -/
namespace Erdos176.Mirror
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 850000

def missing (k i : ℕ) (P : ℤ × ℤ) := core k i (idx i P) ∧ P.2 ∉ steps k (idx i P)
instance (k i : ℕ) (P : ℤ × ℤ) : Decidable (missing k i P) := by
  unfold missing
  infer_instance

def loss (k i : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  if missing k i P then magnitude k i f (idx i P) else 0

def more (k i : ℕ) : Finset Mark :=
  ((range (k+1)) ×ˢ (range (height k i))).sigma (fun br => extras k i (cell k i br.1 br.2))

lemma sum_loss (hk : 1 ≤ k) (i : ℕ) (f : ℕ → ℤ) :
    (∑ P ∈ field k, loss k i f P) =
    ∑ b ∈ range (k+1), ∑ t ∈ range (height k i),
      ((extras k i (cell k i b t)).card:ℤ)*magnitude k i f (cell k i b t) := by
  have he : (∑ u ∈ more k i, magnitude k i f (cell k i u.1.1 u.1.2)) =
      ∑ b ∈ range (k+1), ∑ t ∈ range (height k i),
        ((extras k i (cell k i b t)).card:ℤ)*magnitude k i f (cell k i b t) := by
    rw [more,sum_sigma,sum_product]
    simp only [sum_const,nsmul_eq_mul]
  rw [← he]
  simp only [loss,← sum_filter]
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

lemma loss_le (hs : Period.Signs f) (hi : i < k) (hr : k^2 ≤ (k-i)*(k+r)) :
    (∑ P ∈ field k, loss k i f P) ≤ r*variance k i f := by
  have hk : 1 ≤ k := by omega
  rw [sum_loss hk,variance,mul_sum]
  refine sum_le_sum (fun b hb => ?_)
  rw [← mag_sum i f (mem_range.mp hb),mul_sum]
  refine sum_le_sum (fun t ht => ?_)
  have hc := card_extras hk (core_in (cell_core (mem_range.mp hb) (mem_range.mp ht))) hi hr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (magnitude_nonneg hs _ _ _)

lemma flip_sum (hk : 1 ≤ k) (H : ℤ × ℤ → ℤ) :
    (∑ P ∈ field k, H (flipped k P)) = ∑ P ∈ field k, H P := by
  refine sum_bij' (fun P _ => flipped k P) (fun P _ => flipped k P) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => flipped_in hk h
  · exact fun _ h => flipped_in hk h
  · exact fun P _ => flipped_twice k P
  · exact fun P _ => flipped_twice k P
  · exact fun _ _ => rfl

end Erdos176.Mirror
