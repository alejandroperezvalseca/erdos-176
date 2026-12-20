import Erdos176.Center.Rows

/-! Center the signs in each column after removing the same number of rows at both ends. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j b r : ℕ} {x : ℤ}

def height (k j : ℕ) := k-1-2*j

def cell (k j b r : ℕ) : ℤ := ((j:ℤ)+r)*(k+1)+b

def index (k : ℕ) (x : ℤ) := (x:ZMod (k+1)).val

def column (k j : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  ∑ r ∈ range (height k j), atIdx f (cell k j b r)

def contrast (k j : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  (height k j:ℤ)*atIdx f x-column k j f (index k x)

def magnitude (k j : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  (height k j:ℤ)-atIdx f x*column k j f (index k x)

def spread (k j : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  (height k j:ℤ)^2-column k j f b^2

def variance (k j : ℕ) (f : ℕ → ℤ) :=
  ∑ b ∈ range (k+1), spread k j f b

lemma height_int (hj : 2*j<k) : (height k j:ℤ)=(k:ℤ)-1-2*j := by
  unfold height
  omega

lemma cell_mod (k j b r : ℕ) : (cell k j b r:ZMod (k+1))=(b:ZMod (k+1)) := by
  unfold cell
  push_cast
  rw [show (k:ZMod (k+1))+1=0 by rw [← Nat.cast_add_one,ZMod.natCast_self]]
  ring

lemma cell_index (hb : b<k+1) (j r : ℕ) : index k (cell k j b r)=b := by
  rw [index,cell_mod,ZMod.val_natCast_of_lt hb]

lemma cell_core (hb : b<k+1) (hr : r<height k j) : core k j (cell k j b r) := by
  unfold height at hr
  have hh := mul_nonneg (show (0:ℤ)≤r by omega) (show (0:ℤ)≤k+1 by omega)
  have he := mul_nonneg (show (0:ℤ) ≤ k-1-2*j-r-1 by omega) (show (0:ℤ)≤k+1 by omega)
  have hb' : (b:ℤ)<k+1 := by omega
  unfold cell core
  constructor <;> linarith

lemma cell_inj (k j b : ℕ) {r t : ℕ} (he : cell k j b r=cell k j b t) : r=t := by
  unfold cell at he
  have h := mul_right_cancel₀ (show (k:ℤ)+1 ≠ 0 by omega) (add_right_cancel he)
  omega

lemma core_cell (hx : core k j x) :
    ∃ b ∈ range (k+1), ∃ r ∈ range (height k j), x=cell k j b r := by
  have h : (0:ℤ)<k+1 := by omega
  let c := x/((k:ℤ)+1)
  let a := x%((k:ℤ)+1)
  have hc : x=a+c*((k:ℤ)+1) := by
    unfold c a
    rw [mul_comm,Int.emod_add_mul_ediv]
  have hl : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have hu : a<k+1 := Int.emod_lt_of_pos _ h
  have h1 : j ≤ c := by
    by_contra hb
    have := mul_le_mul_of_nonneg_right (show c+1≤j by omega) h.le
    linarith only [this,hc,hu,hx.1]
  have h2 : c < (k:ℤ)-1-j := by
    by_contra hb
    have := mul_le_mul_of_nonneg_right (le_of_not_gt hb) h.le
    linarith only [this,hc,hl,hx.2]
  refine ⟨a.toNat,mem_range.mpr (by omega),(c-j).toNat,mem_range.mpr (by unfold height;omega),?_⟩
  rw [cell,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg hl,add_sub_cancel,add_comm]
  exact hc

lemma column_bound (hs : Period.Signs f) (k j b : ℕ) :
    |column k j f b| ≤ height k j := by
  have hh (r : ℕ) : |atIdx f (cell k j b r)|=(1:ℤ) := by
    rcases hs (cell k j b r).toNat with h|h <;> simp [atIdx,h]
  unfold column
  exact (abs_sum_le_sum_abs _ _).trans (by simp [hh])

lemma contrast_eq (hs : Period.Signs f) (k j : ℕ) (x : ℤ) :
    contrast k j f x = atIdx f x*magnitude k j f x := by
  rcases hs x.toNat with h|h <;> simp [contrast,magnitude,atIdx,h]
  ring

lemma magnitude_nonneg (hs : Period.Signs f) (k j : ℕ) (x : ℤ) : 0 ≤ magnitude k j f x := by
  have hh := abs_le.mp (column_bound hs k j (index k x))
  rcases hs x.toNat with h|h <;> simp [magnitude,atIdx,h] <;> omega

lemma contrast_abs (hs : Period.Signs f) (k j : ℕ) (x : ℤ) :
    |contrast k j f x|=magnitude k j f x := by
  rw [contrast_eq hs,abs_mul,abs_of_nonneg (magnitude_nonneg hs k j x)]
  rcases hs x.toNat with h|h <;> simp [atIdx,h]

end Erdos176.Center
