import Erdos176.Trim.Sector

/-! A separated set of residues need not contain a representative of every pair. -/
namespace Erdos176.Diagonal
open Finset Four Stability Cycle Grid Cap Center Interior Trim
variable {k h i j v r : ℕ} {f : ℕ → ℤ} {w G : ZMod (k+1) → ℤ}
variable {d : ZMod (k+1)} {S : Finset (ZMod (k+1))}
set_option maxHeartbeats 850000

lemma separate_union (hs : separate S h) (F : ZMod (k+1) → ℤ)
    (hf : ∀ b, 0 ≤ F b) :
    (∑ d ∈ S, F d)+(∑ d ∈ S, F (d+(h:ZMod (k+1)))) ≤ ∑ d, F d := by
  let a := (h:ZMod (k+1))
  have hi : Set.InjOn (fun d => d+a) (S : Set (ZMod (k+1))) := by
    intro x _ y _ he
    exact add_right_cancel he
  have hd : Disjoint S (S.image (fun d => d+a)) := by
    rw [disjoint_left]
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact hs y hy hx
  have he := sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ (S ∪ S.image (fun d => d+a)))
    (fun b _ _ => hf b)
  rw [sum_union hd,sum_image hi] at he
  exact he

lemma at_most_half (hp : k+1=2*h) (hs : separate S h) : S.card ≤ h := by
  have hh := separate_union hs (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hh
  omega

lemma part_budget (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (hs : separate S h) :
    4*((k:ℤ)-4*j-3)*(∑ d ∈ S, errors k h j f d) ≤ variance k j f := by
  have ht := sum_le_sum (s:=S) (fun d _ => one_pair safe hk hp hj d)
  rw [← mul_sum,sum_add_distrib] at ht
  rw [← mass_total]
  exact ht.trans (separate_union hs _ (fun b => spread_pos safe.sign j (ZMod.val_lt b)))

lemma multiplied_budget (safe : Safe (k^2) k f) (hk : 2 ≤ k) (hp : k+1=2*h)
    (hj : 4*(2*j+2) ≤ k+1) (r : ℕ) (hs : separate (S.image (mult (k+1) r)) h)
    (hi : Set.InjOn (mult (k+1) r) (S : Set (ZMod (k+1)))) :
    4*((k:ℤ)-4*j-3)*(∑ d ∈ S, errors k h j f (mult (k+1) r d)) ≤ variance k j f := by
  rw [← sum_image hi]
  exact part_budget safe hk hp hj hs

end Erdos176.Diagonal
