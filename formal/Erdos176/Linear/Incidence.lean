import Erdos176.Linear.Comparison

/-! At a fixed step each of the six translated site maps is injective. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {h y c : ℕ}

lemma pivot_unique (hk : 0<k) (hy : y<k) (ht : t<k)
    (he : pivot k y c = pivot k t i) : y=t ∧ c=i := by
  have hh := congrArg (fun z => z%k) he
  simp only [pivot,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt ht] at hh
  subst t
  exact ⟨rfl,Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel he))⟩

lemma translate_cover (R : Finset (ZMod k)) (hk : 7≤k) (hp : 2*h=k+1) (hd : d<h)
    (l r : ℕ) (hl : l≤d) (F : ℕ → ℤ) (hf : ∀ x, 0≤F x)
    (ht : ∀ z, d≤z → z+(k+1)*d < size k → F (z-l+r)≠0 → z-l+r<n) :
    (∑ y ∈ rows R d, ∑ c ∈ range (h-3), F (pivot k y c-l+r)) ≤
      ∑ a ∈ range n, F a := by
  let S := (rows R d) ×ˢ (range (h-3))
  let u (x : ℕ × ℕ) := pivot k x.1 x.2-l+r
  have hs (x : ℕ × ℕ) (hx : x∈S) :
      x.1<k ∧ d≤pivot k x.1 x.2 ∧ pivot k x.1 x.2+(k+1)*d < size k := by
    have hh := mem_product.mp hx
    have hy := mem_range.mp (mem_filter.mp hh.1).1
    exact ⟨hy,pivot_fits hk hp hy (mem_range.mp hh.2) hd⟩
  have hi : Set.InjOn u S := by
    intro x hx a ha he
    obtain ⟨hy,h1,_⟩ := hs x hx
    obtain ⟨ha',h2,_⟩ := hs a ha
    unfold u at he
    have he' : pivot k x.1 x.2 = pivot k a.1 a.2 := by omega
    exact Prod.ext_iff.mpr (pivot_unique (by omega) hy ha' he')
  have hv := image_bound S (range n) u F hf hi (fun x hx hh =>
    mem_range.mpr (ht _ (hs x hx).2.1 (hs x hx).2.2 hh))
  simpa only [S,sum_product,u] using hv

lemma mistake_cover (R : Finset (ZMod k)) (hk : 7≤k) (hp : 2*h=k+1) (hd : d<h)
    (l r : ℕ) (hl : l≤d) (hr : r≤(k+1)*d) (f F : ℕ → ℤ) :
    (∑ y ∈ rows R d, ∑ c ∈ range (h-3), mistake f F (pivot k y c-l+r)) ≤ errors k f F := by
  apply translate_cover R hk hp hd l r hl (mistake f F) (fun _ => (gap_bounds _ _).1)
  have he := size_add (k:=k) (by omega)
  rw [sq] at he
  rw [Nat.mul_succ]
  intro z _ hh _
  omega

lemma line_cover (R : Finset (ZMod k)) (hk : 7≤k) (hp : 2*h=k+1) (hd : d<h)
    (l r : ℕ) (hl : l≤d) (f : ℕ → ℤ) :
    (∑ y ∈ rows R d, ∑ c ∈ range (h-3), toll R f (pivot k y c-l+r) d) ≤ lineMass R f d :=
  translate_cover R hk hp hd l r hl (fun a => toll R f a d)
    (fun _ => toll_pos _ _ _ _) (fun _ _ _ hh => supported _ _ (by omega) hh)

end Erdos176.Linear
