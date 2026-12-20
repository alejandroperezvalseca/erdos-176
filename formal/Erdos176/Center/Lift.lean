import Erdos176.Center.Space
import Erdos176.Center.Strips

/-! Parametrize the support of a centered test by its column, row and signed step. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b r : ℕ} {x d : ℤ}

def idx (j : ℕ) (P : ℤ × ℤ) := P.1+j*P.2
def ray (j : ℕ) (x d : ℤ) := (x-j*d,d)
def selected (k j : ℕ) (P : ℤ × ℤ) :=
  core k j (idx j P) ∧ P.2 ∈ used k (idx j P)

instance (k j : ℕ) (P : ℤ × ℤ) : Decidable (selected k j P) := by
  unfold selected core
  infer_instance

def test (k j : ℕ) (f : ℕ → ℤ) (P : ℤ × ℤ) :=
  if selected k j P then contrast k j f (idx j P) else 0

lemma idx_ray (j : ℕ) (x d : ℤ) : idx j (ray j x d)=x := by
  simp [idx,ray]

lemma ray_field (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k) (hd : d ∈ used k x) :
    ray j x d ∈ field k := by
  obtain ⟨hne,h⟩ := mem_erase.mp hd
  have hh := nested hk hx h (Nat.zero_le _) hj
  rw [Nat.cast_zero,sub_zero] at hh
  exact (mem_field hk).mpr ⟨core_in hh.1,mem_erase.mpr ⟨hne,hh.2⟩⟩

lemma ray_test (hk : 1 ≤ k) (hx : core k j x) (hj : j ≤ k) (hd : d ∈ used k x)
    (hi : i ≤ j) :
    test k i f (ray j x d)=contrast k i f (x-((j:ℤ)-i)*d) := by
  obtain ⟨hne,h⟩ := mem_erase.mp hd
  have hh := nested hk hx h hi hj
  have he : idx i (ray j x d)=x-((j:ℤ)-i)*d := by simp [idx,ray];ring
  have hs : selected k i (ray j x d) := by
    rw [selected,he]
    exact ⟨hh.1,mem_erase.mpr ⟨hne,hh.2⟩⟩
  rw [test,if_pos hs,he]

abbrev Mark := Sigma (fun _ : ℕ × ℕ => ℤ)

def marks (k j : ℕ) : Finset Mark :=
  ((range (k+1)) ×ˢ (range (height k j))).sigma (fun br => used k (cell k j br.1 br.2))

def emit (k j : ℕ) (u : Mark) := ray j (cell k j u.1.1 u.1.2) u.2

lemma sum_lift (hk : 1 ≤ k) (hj : j ≤ k) (H : (ℤ × ℤ) → ℤ) :
    (∑ P ∈ field k, test k j f P * H P) =
    ∑ b ∈ range (k+1), ∑ r ∈ range (height k j), ∑ d ∈ used k (cell k j b r),
      contrast k j f (cell k j b r)*H (ray j (cell k j b r) d) := by
  have he : (∑ u ∈ marks k j, contrast k j f (cell k j u.1.1 u.1.2) * H (emit k j u)) =
      ∑ b ∈ range (k+1), ∑ r ∈ range (height k j), ∑ d ∈ used k (cell k j b r),
        contrast k j f (cell k j b r)*H (ray j (cell k j b r) d) := by
    rw [marks,sum_sigma,sum_product]
    rfl
  rw [← he]
  simp only [test,ite_mul,zero_mul,← sum_filter]
  symm
  refine sum_bij (fun u _ => emit k j u) ?_ ?_ ?_ ?_
  · rintro ⟨⟨b,r⟩,d⟩ h
    simp only [marks,mem_sigma,mem_product,mem_range] at h
    have hx := cell_core h.1.1 h.1.2
    exact mem_filter.mpr ⟨ray_field hk hx hj h.2,by
      simp only [selected,emit,idx_ray]
      exact ⟨hx,h.2⟩⟩
  · rintro ⟨⟨b,r⟩,d⟩ h ⟨⟨c,t⟩,e⟩ h' he
    simp only [marks,mem_sigma,mem_product,mem_range] at h h'
    have hc := congrArg (idx j) he
    simp only [emit,idx_ray] at hc
    have hb := congrArg (index k) hc
    rw [cell_index h.1.1,cell_index h'.1.1] at hb
    have hd : d=e := congrArg Prod.snd he
    subst c
    rw [cell_inj k j b hc,hd]
  · rintro ⟨a,d⟩ h
    obtain ⟨hx,hd⟩ := (mem_filter.mp h).2
    obtain ⟨b,hb,r,hr,he⟩ := core_cell hx
    refine ⟨⟨(b,r),d⟩,?_,?_⟩
    · simp only [marks,mem_sigma,mem_product]
      exact ⟨⟨hb,hr⟩,he ▸ hd⟩
    · simp [emit,ray,← he,idx]
  · intro u _
    simp only [emit,idx_ray]

end Erdos176.Center
