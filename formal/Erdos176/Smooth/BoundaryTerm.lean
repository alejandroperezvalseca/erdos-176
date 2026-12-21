import Erdos176.Smooth.Boundary
import Erdos176.Smooth.RowTerm

/-! Charge the relocated windows only for the change in flux. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

variable {G : Circle k → Circle k → ℤ} {P : ℤ × ℤ} {X : ℤ}

lemma border_mass (hk : 1 ≤ k) (G : Circle k → Circle k → ℤ) :
    (∑ P ∈ exposed k, |G (encode k P).1 (encode k P).2|) ≤ total_abs G := by
  let J (u : Circle k × Circle k) : ℤ := |G u.1 u.2|
  have he : (∑ u ∈ (exposed k).image (encode k), J u) ≤ ∑ u, J u := by
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [sum_image (encode_inj hk),Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)] at he
  simpa only [J,total_abs] using he

def moved (k : ℕ) := (exposed k).filter (fun P => target k P=0)

lemma count_moved (hk : 1 ≤ k) : (moved k).card ≤ k+1 := by
  have hh : Set.InjOn (fun P : ℤ × ℤ => (P.2:Circle k)) ↑(moved k) := by
    intro P hP Q hQ he
    obtain ⟨hp,hp'⟩ := mem_filter.mp hP
    obtain ⟨hq,hq'⟩ := mem_filter.mp hQ
    apply encode_inj hk hp hq
    simpa only [encode_eq hk hp,encode_eq hk hq,hp',hq',if_true,Prod.mk.injEq,true_and] using he
  have he := card_le_card_of_injOn _ (t:=(univ : Finset (Circle k))) (fun P _ => show (P.2:Circle k) ∈ (univ : Finset (Circle k)) from mem_univ _) hh
  simpa only [card_univ,ZMod.card] using he

lemma relocate (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : ∀ b, |G b b-G 0 b| ≤ X) (hP : P ∈ exposed k) :
    mid k f P*lift G P ≤ mid k f P*G (encode k P).1 (encode k P).2+
      (if target k P=0 then X else 0) := by
  rw [encode_eq hk hP,lift]
  by_cases hh : target k P=0
  · have hb : (P.1:Circle k)=(P.2:Circle k) := by
      have hy : (flipped k P).1=0 := hh
      have hf := flip_cast k P
      rw [hy,Int.cast_zero] at hf
      exact sub_eq_zero.mp hf.symm
    simp only [hh,if_true,hb]
    have hu := mid_small safe hk (mem_filter.mp hP).1
    have hm : mid k f P*(G P.2 P.2-G 0 P.2) ≤ X := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hx _)
    linarith only [hm]
  simp only [if_neg hh,add_zero,le_refl]

lemma border_shift (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : ∀ b, |G b b-G 0 b| ≤ X) :
    (∑ P ∈ exposed k, mid k f P*lift G P) ≤
      (∑ P ∈ exposed k, mid k f P*G (encode k P).1 (encode k P).2)+((k:ℤ)+1)*X := by
  have he := sum_le_sum (s:=exposed k) (fun _ hP => relocate safe hk hx hP)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at he
  apply he.trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_moved hk)
    ((abs_nonneg _).trans (hx 0))

theorem boundary_term (safe : Safe (k^2) k f) (hk : 1 ≤ k)
    (hx : ∀ b, |G b b-G 0 b| ≤ X) :
    (∑ P ∈ exposed k, mid k f P*lift G P) ≤ total_abs G+((k:ℤ)+1)*X := by
  apply (border_shift safe hk hx).trans
  gcongr
  apply le_trans _ (border_mass hk G)
  refine sum_le_sum fun P hP => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mid_small safe hk (mem_filter.mp hP).1)

lemma flux_change (hs : Period.Signs f) (hk : 1 ≤ k) {u : ℕ → ℤ} {A : ℤ}
    (hu : ∀ i, 0 ≤ u i) (ha : ∑ i ∈ range L, u i=A) (b : Circle k) :
    |flux L u (V k f) b b-flux L u (V k f) 0 b| ≤ 4*A*((k:ℤ)-1) := by
  have hp : 0 ≤ A := ha ▸ sum_nonneg (fun _ _ => hu _)
  have he := derivative L u (V k f) b b ha
  rw [sub_self] at he
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp]
  have hb := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (V_bound hs hk b) (V_bound hs hk 0))) hp
  linarith only [hb,kernel_bound L u (V k f) b b (V_bound hs hk) hu ha]

end Erdos176.Smooth
