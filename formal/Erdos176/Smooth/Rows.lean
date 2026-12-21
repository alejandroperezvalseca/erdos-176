import Erdos176.Smooth.Cosets
import Erdos176.Center.Lift

/-! Complete the row of positions and the row of available steps to the same circle. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

def square (k : ℕ) := Ico 0 ((k:ℤ)^2)

lemma sites (k : ℕ) (H : ℤ × ℤ → ℤ) (hk : 1 ≤ k) :
    (∑ P ∈ field k, H P) = ∑ x ∈ square k, ∑ d ∈ used k x, H (x,d) := by
  symm
  rw [sum_sigma' (σ:=fun _ : ℤ => ℤ)]
  refine sum_bij (fun u _ => (u.1,u.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,d⟩ h
    simpa only [mem_sigma,square,mem_Ico,mem_field hk,inside] using h
  · rintro ⟨x,d⟩ _ ⟨y,e⟩ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  · rintro ⟨x,d⟩ h
    obtain ⟨hx,hd⟩ := (mem_field hk).mp h
    exact ⟨⟨x,d⟩,mem_sigma.mpr ⟨mem_Ico.mpr hx,hd⟩,rfl⟩
  · exact fun _ _ => rfl

def missing (k : ℕ) (x : ℤ) : Circle k := (k:Circle k)-↑(x/k)

lemma shifted_period (F : Circle k → ℤ) (c : Circle k) :
    (∑ i ∈ range k, F ((i:Circle k)-c)) =
      (∑ d, F d)-F (k-c) := by
  have he := Grid.sum_range_cycle (fun a : Circle k => F (a-c))
  rw [sum_range_succ] at he
  refine eq_sub_of_add_eq (he.trans ?_)
  exact Fintype.sum_equiv (Equiv.subRight c) _ _ (by intro a;rfl)

lemma complete (hk : 1 ≤ k) (hx : inside k x) (F : Circle k → ℤ) :
    (∑ d ∈ used k x, F d) = (∑ d, F d)-F (missing k x)-F 0 := by
  rw [sum_used hk hx,sum_steps]
  simp only [Int.cast_zero,Int.cast_sub,Int.cast_natCast,shifted_period,missing]

def site (k c t : ℕ) := (c:ℤ)*k+t

lemma row_repr (hk : 1 ≤ k) (hx : inside k x) :
    ∃ c ∈ range k, ∃ t ∈ range k, x=site k c t := by
  have hp : (0:ℤ)<k := by omega
  have h := (mem_steps hk).mpr (show inside k (x+(k:ℤ)*0) by simpa)
  obtain ⟨c,hc,he⟩ := mem_image.mp h
  have he' : (c:ℤ)=x/k := sub_eq_zero.mp he
  have hr := Int.emod_nonneg x (ne_of_gt hp)
  have ht := Int.emod_lt_of_pos x hp
  refine ⟨c,hc,(x%k).toNat,mem_range.mpr (by omega),?_⟩
  rw [site,he',Int.toNat_of_nonneg hr]
  linarith only [Int.emod_add_mul_ediv x k]

lemma site_in {c t : ℕ} (hc : c<k) (ht : t<k) : inside k (site k c t) := by
  unfold inside site
  have he := mul_nonneg (show (0:ℤ) ≤ k-1-c by omega) (show (0:ℤ) ≤ k by omega)
  exact ⟨by positivity,by linarith⟩

lemma site_div (c : ℕ) {t : ℕ} (ht : t<k) : site k c t / k = (c:ℤ) := by
  unfold site
  rw [add_comm,Int.add_mul_ediv_right _ _ (show (k:ℤ) ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

lemma rows (hk : 1 ≤ k) (F : ℤ → ℤ) :
    (∑ x ∈ square k, F x) = ∑ c ∈ range k, ∑ t ∈ range k, F (site k c t) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun u _ => site k u.1 u.2) ?_ ?_ ?_ ?_
  · rintro ⟨c,t⟩ h
    simp only [mem_product,mem_range] at h
    exact mem_Ico.mpr (site_in h.1 h.2)
  · rintro ⟨c,t⟩ h ⟨c',t'⟩ h' he
    simp only [mem_product,mem_range] at h h'
    have hh := congrArg (fun z : ℤ => z/k) he
    dsimp only at hh he
    rw [site_div c h.2,site_div c' h'.2] at hh
    have hc : c=c' := by omega
    subst c'
    unfold site at he
    exact Prod.ext rfl (by dsimp;omega)
  · intro x hx
    obtain ⟨c,hc,t,ht,he⟩ := row_repr hk (mem_Ico.mp hx)
    exact ⟨(c,t),mem_product.mpr ⟨hc,ht⟩,he.symm⟩
  · exact fun _ _ => rfl

lemma site_cast (k c t : ℕ) : (site k c t:Circle k) = (t:Circle k)-c := by
  unfold site
  push_cast
  have he : (k:Circle k) = -1 := eq_neg_of_add_eq_zero_left (by
    rw [← Nat.cast_add_one,ZMod.natCast_self])
  rw [he]
  ring

lemma row_count (k c : ℕ) (F : Circle k → ℤ) :
    (∑ t ∈ range k, F (site k c t)) = (∑ b, F b)-F (k-c) := by
  simp only [site_cast,shifted_period]

lemma skip_zero (F : Circle k → ℤ) :
    (∑ c ∈ range k, F (k-c)) = (∑ b, F b)-F 0 := by
  have he := Grid.sum_range_cycle (fun c : Circle k => F (k-c))
  rw [sum_range_succ,sub_self] at he
  refine eq_sub_of_add_eq (he.trans ?_)
  exact Fintype.sum_equiv (Equiv.subLeft (k:Circle k)) _ _ (by intro a;rfl)

end Erdos176.Smooth
