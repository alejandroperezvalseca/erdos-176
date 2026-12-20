import Erdos176.Jump
import Erdos176.Dyadic

/-! Assign shifts to their two windows and charge the total to the deficit. -/
namespace Erdos176.Many
open Finset

lemma backup_h (n q h : ℕ) (D : ℕ × ℕ → ℤ) (hD : ∀ x, 0 ≤ D x) :
    (∑ x ∈ box n, wt n (q+h) x * D (x.1+h*x.2,x.2)) ≤
      ∑ x ∈ box n, wt n q x * D x := by
  let B (y : ℕ × ℕ) := ((y.1-h*y.2 : ℕ):ℤ) * ((n-(y.1+q*y.2) : ℕ):ℤ)
  have he : ∀ a d, B (a+h*d,d) = wt n (q+h) (a,d) := by
    intro a d
    simp only [B,wt,Nat.add_sub_cancel]
    rw [show a+h*d+q*d=a+(q+h)*d by ring]
  have h : (∑ x ∈ box n, wt n (q+h) x * D (x.1+h*x.2,x.2)) =
      ∑ y ∈ box n, B y * D y := by
    refine sum_bij_ne_zero (fun x _ _ => (x.1+h*x.2,x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a,d⟩ hx hv
      have e := wt_support (left_ne_zero_of_mul hv)
      simp only [Nat.add_mul] at e
      simp only [box,mem_product,mem_range] at hx
      simp only [box,mem_product,mem_range]
      omega
    · rintro ⟨a,d⟩ _ _ ⟨a',d'⟩ _ _ ee
      simp only [Prod.mk.injEq] at ee ⊢
      obtain ⟨hea,rfl⟩ := ee
      omega
    · rintro ⟨a,d⟩ hy hv
      simp only [box,mem_product,mem_range] at hy
      have hda : h*d ≤ a := by
        by_contra hn
        simp [B,show a-h*d=0 by omega] at hv
      refine ⟨(a-h*d,d), ?_, ?_, ?_⟩
      · simp only [box,mem_product,mem_range]
        omega
      · simp only [← he,Nat.sub_add_cancel hda]
        exact hv
      · simp [Nat.sub_add_cancel hda]
    · rintro ⟨a,d⟩ _ _
      simp only [he]
  rw [h]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (hD x)
  unfold B wt
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

lemma sum_mono (n p q : ℕ) (hp : p ≤ q) (g : ℕ × ℕ → ℤ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ box n, wt n q x * g x) ≤ ∑ x ∈ box n, wt n p x * g x := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (hg x)
  unfold wt
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have := Nat.mul_le_mul_right x.2 hp
  omega

def radius (k t : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) :=
  if x.2 = 0 then (0:ℤ) else max 0 ((t:ℤ) - |ap k f x.1 x.2|)

lemma radius_nonneg (k t : ℕ) (f : ℕ → ℤ) (x : ℕ × ℕ) : 0 ≤ radius k t f x := by
  unfold radius
  split
  · exact le_rfl
  · exact le_max_left _ _

lemma radius_deficit (k t : ℕ) (ht : t^2 ≤ k) (f : ℕ → ℤ) (x : ℕ × ℕ) :
    (t:ℤ)*radius k t f x ≤ deficit k f x := by
  by_cases hd : x.2 = 0
  · simp [radius,deficit,hd]
  let s := ap k f x.1 x.2
  have he : |s|^2 = s^2 := by
    rw [abs_eq_max_neg,max_def]
    split <;> ring
  have ht' : (t:ℤ)^2 ≤ k := by exact_mod_cast ht
  simp only [radius,deficit,if_neg hd]
  change (t:ℤ)*max 0 ((t:ℤ)-|s|) ≤ max 0 ((k:ℤ)-s^2)
  by_cases hs : |s| ≤ (t:ℤ)
  · rw [max_eq_right (sub_nonneg.mpr hs)]
    apply le_max_of_le_right
    linarith only [he,ht',mul_le_mul_of_nonneg_right hs (abs_nonneg s)]
  rw [max_eq_left (show (t:ℤ)-|s| ≤ 0 by omega),mul_zero]
  exact le_max_left _ _

lemma root_abs (k t : ℕ) (ht : k < (t+1)^2) (z : ℤ) (hz : z^2 ≤ (k:ℤ)) :
    |z| ≤ (t:ℤ) := by
  have ht' : (k:ℤ) < ((t:ℤ)+1)^2 := by exact_mod_cast ht
  rw [abs_le]
  constructor
  · by_contra h
    have hu : (t:ℤ)+1 ≤ -z := by omega
    nlinarith
  · by_contra h
    have hu : (t:ℤ)+1 ≤ z := by omega
    nlinarith

lemma charge_jump (n q k t h : ℕ) (hq : k-1+h ≤ q)
    (ht : k < (t+1)^2) (hh : 3*h ≤ t) (f : ℕ → ℤ)
    (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) (x : ℕ × ℕ)
    (hw : wt n q x ≠ 0) :
    jump k f h x ^ 2 ≤ charge (radius k t f x) h +
      charge (radius k t f (x.1+h*x.2,x.2)) h := by
  by_cases hd : x.2 = 0
  · simp [jump,radius,charge,hd, show 0 ≤ 4*(h:ℤ)^2 by positivity]
  obtain ⟨ha,he⟩ := wt_support hw
  have hu := Nat.mul_le_mul_right x.2 hq
  rw [Nat.add_mul] at hu
  have h1 := root_abs k t ht _ (hs x.1 x.2 ha (by omega) (by omega))
  have h2 := root_abs k t ht _ (hs (x.1+h*x.2) x.2 (by omega) (by omega) (by omega))
  simp only [radius,if_neg hd,max_eq_right (sub_nonneg.mpr h1),max_eq_right (sub_nonneg.mpr h2)]
  rw [add_comm (charge _ _)]
  exact local_charge _ _ _ h (by omega) h2 h1 (jump_size k f hf h x)

lemma energy_upper (n q k t h : ℕ) (hq : k-1+h ≤ q)
    (ht : k < (t+1)^2) (hh : 3*h ≤ t) (f : ℕ → ℤ)
    (hf : ∀ i, f i ^ 2 = 1) (hs : Small n k f) :
    energy n q k f h ≤ 2*∑ x ∈ box n, wt n (k-1) x * charge (radius k t f x) h := by
  let D (x : ℕ × ℕ) := charge (radius k t f x) h
  have hD (x : ℕ × ℕ) : 0 ≤ D x := le_min (by positivity) (sq_nonneg _)
  have h1 := sum_mono n (k-1) q (by omega) D hD
  have h2 := (sum_mono n (k-1+h) q hq (fun x => D (x.1+h*x.2,x.2))
    (fun _ => hD _)).trans (backup_h n (k-1) h D hD)
  rw [two_mul]
  apply le_trans _ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hw : wt n q x = 0
  · simp [hw]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (charge_jump n q k t h hq ht hh f hf hs x hw)
    (wt_nonneg _ _ _)

end Erdos176.Many
