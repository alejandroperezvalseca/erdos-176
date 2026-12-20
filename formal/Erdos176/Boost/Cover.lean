import Erdos176.Boost.Prefix

/-! Lower bound for the total coefficient at a given interval and spacing. -/
namespace Erdos176.Boost
open Finset

def inside (n q d x r i : ℕ) :=
  i+r ≤ q ∧ i*d+2*q ≤ x ∧ x+(q-i)*d+2*q ≤ n

instance (n q d x r i : ℕ) : Decidable (inside n q d x r i) := by
  unfold inside
  infer_instance

def piece (n q d x r i : ℕ) : ℤ :=
  if inside n q d x r i then coef q r i else 0

def cover (n q d x r : ℕ) : ℤ :=
  ∑ i ∈ range (q+1), piece n q d x r i

lemma piece_nonneg (n q d x r i : ℕ) : 0 ≤ piece n q d x r i := by
  unfold piece
  split
  next h =>
    have := h.1
    have hu : 0 ≤ (q:ℤ)-r-i := by omega
    unfold coef
    positivity
  exact le_rfl

lemma cover_reflect (n q d x y r : ℕ) (hr : r ≤ q) (he : x+y+r*d=n) :
    cover n q d x r = cover n q d y r := by
  have trim (z : ℕ) : cover n q d z r = ∑ i ∈ range (q-r+1), piece n q d z r i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    have hx : ¬ i+r ≤ q := by rw [mem_range] at hi; omega
    simp [piece,inside,hx]
  rw [trim,trim]
  refine sum_bij (fun i _ => q-r-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range]
    dsimp only; omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    dsimp only at he; omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨q-r-j,mem_range.mpr (by omega),by dsimp only; omega⟩
  intro i hi
  rw [mem_range] at hi
  have h2 : (q-r-i)*d+r*d=(q-i)*d := by rw [← Nat.add_mul]; congr 1; omega
  have h3 : (q-(q-r-i))*d = r*d+i*d := by rw [← Nat.add_mul]; congr 1; omega
  have ho : inside n q d x r i ↔ inside n q d y r (q-r-i) := by
    unfold inside
    omega
  have hc : coef q r i = coef q r (q-r-i) := by
    unfold coef
    rw [show ((q-r-i:ℕ):ℤ)=(q:ℤ)-r-i by omega]
    ring
  simp only [piece,ho,hc]

lemma prefix_cover (n q d x r l : ℕ) (hl : l+r ≤ q)
    (hx : l*d+2*q ≤ x) (hy : x+q*d+2*q ≤ n) :
    ∑ i ∈ range (l+1), coef q r i ≤ cover n q d x r := by
  have h : ∀ i ∈ range (l+1), coef q r i = piece n q d x r i := by
    intro i hi
    rw [mem_range] at hi
    have h1 := Nat.mul_le_mul_right d (show i ≤ l by omega)
    have h2 := Nat.mul_le_mul_right d (Nat.sub_le q i)
    exact (if_pos (show inside n q d x r i by unfold inside; omega)).symm
  rw [sum_congr rfl h]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
    piece_nonneg n q d x r i

lemma cover_one (n q d A B u v r : ℕ)
    (hd : 1 ≤ d) (hdq : d ≤ q) (hr : 0 < r) (hrq : r < q)
    (ha : 30*q+3*d^2 ≤ 10*A) (hb : 0 < B) (hu : 0 < u) (hv : 0 < v) (huv : u+v ≤ B)
    (ht : 5*q^2 ≤ 3*B) (hk : 5*q*d ≤ 2*B) (hy : A+u+q*d+2*q ≤ n) :
    4*(q:ℤ)^2*(q-r:ℤ)*u*v ≤ 3*(B:ℤ)^2*cover n q d (A+u) r := by
  let l := min (q-r) ((A+u-2*q)/d)
  have hl : l+r ≤ q := by unfold l; omega
  have hx : l*d+2*q ≤ A+u := by
    have hh := (Nat.le_div_iff_mul_le hd).mp (min_le_right (q-r) ((A+u-2*q)/d))
    unfold l
    omega
  have he : (l:ℤ)=(q:ℤ)-r ∨ ((q:ℤ)-r)*(10*u+3*(d:ℤ)^2) ≤ 10*q*d*l := by
    by_cases h : q-r ≤ ((A+u-2*q)/d)
    · left; unfold l; rw [min_eq_left h]; omega
    right
    have h1 : (A+u-2*q)/d = l := (min_eq_right (le_of_not_ge h)).symm
    have h2 := Nat.div_add_mod (A+u-2*q) d
    rw [h1] at h2
    have h3 := Nat.mod_lt (A+u-2*q) hd
    have h4 : 10*u+3*d^2 ≤ 10*(d*l) := by omega
    have h5 := Nat.mul_le_mul_left q h4
    have h6 : (q:ℤ)*(10*u+3*(d:ℤ)^2) ≤ (q:ℤ)*(10*(d*l:ℤ)) := by exact_mod_cast h5
    linarith only [h6,show 0 ≤ (r:ℤ)*(10*u+3*(d:ℤ)^2) by positivity]
  have h1 := major q r l hr hl
  have h2 := prefix_cover n q d (A+u) r l hl hx hy
  exact cover_algebra (q:ℤ) r d B (q-r:ℤ) l u v (cover n q d (A+u) r)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg l)
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast ht)
    (by exact_mod_cast hk) he (by linarith only [h1,h2])

lemma covered (n q d A B u v r : ℕ)
    (hd : 1 ≤ d) (hdq : d ≤ q) (hr : 0 < r) (hrq : r < q)
    (ha : 30*q+3*d^2 ≤ 10*A) (hb : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (huv : u+v+d*r=B) (hn : B+2*A=n)
    (ht : 5*q^2 ≤ 3*B) (hk : 5*q*d ≤ 2*B) :
    4*(q:ℤ)^2*(q-r:ℤ)*u*v ≤ 3*(B:ℤ)^2*cover n q d (A+u) r := by
  by_cases hy : A+u+q*d+2*q ≤ n
  · exact cover_one n q d A B u v r hd hdq hr hrq ha hb hu hv (by omega) ht hk hy
  rw [cover_reflect n q d (A+u) (A+v) r hrq.le (by rw [Nat.mul_comm r d];omega)]
  have hk' : 5*(q*d) ≤ 2*B := by rwa [← Nat.mul_assoc]
  have he := cover_one n q d A B v u r hd hdq hr hrq ha hb hv hu (by omega) ht hk (by omega)
  linarith only [he]

end Erdos176.Boost
