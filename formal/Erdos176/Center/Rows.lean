import Erdos176.Cycle.Paths

/-! Signed steps from a given position form an interval of exactly k elements when zero is included. -/
namespace Erdos176.Center
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 800000

variable {i j : ℕ} {x y d : ℤ}

def inside (k : ℕ) (x : ℤ) := 0 ≤ x ∧ x < (k:ℤ)^2
def core (k j : ℕ) (x : ℤ) :=
  (j:ℤ)*(k+1) ≤ x ∧ x < ((k:ℤ)-1-j)*(k+1)

def steps (k : ℕ) (x : ℤ) :=
  (range k).image (fun a : ℕ => (a:ℤ)-x/k)

def used (k : ℕ) (x : ℤ) := (steps k x).erase 0

def atIdx (f : ℕ → ℤ) (x : ℤ) := f x.toNat

def window (k : ℕ) (f : ℕ → ℤ) (x d : ℤ) :=
  ∑ r ∈ range (k+1), atIdx f (x+r*d)

lemma core_in (hx : core k j x) : inside k x := by
  unfold core at hx
  have hh : (0:ℤ) ≤ (j:ℤ)*(k+1) := by positivity
  unfold inside
  constructor <;> linarith only [hx.1,hx.2,hh]

lemma between (hx : inside k x) (hy : inside k (x+k*d)) {s : ℤ}
    (hs : 0 ≤ s) (ht : s ≤ k) : inside k (x+s*d) := by
  unfold inside at *
  rcases le_total d 0 with h|h
  · have := mul_nonpos_of_nonneg_of_nonpos hs h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h
    constructor <;> linarith
  · have := mul_nonneg hs h
    have := mul_nonneg (sub_nonneg.mpr ht) h
    constructor <;> linarith

lemma step_inj (k : ℕ) (x : ℤ) :
    Set.InjOn (fun a : ℕ => (a:ℤ)-x/k) ↑(range k) := by
  intro a _ b _ he
  dsimp at he
  omega

lemma sum_steps (k : ℕ) (x : ℤ) (F : ℤ → ℤ) :
    (∑ d ∈ steps k x, F d) = ∑ a ∈ range k, F ((a:ℤ)-x/k) :=
  sum_image (step_inj k x)

lemma mem_steps (hk : 1 ≤ k) :
    d ∈ steps k x ↔ inside k (x+(k:ℤ)*d) := by
  have hk' : (0:ℤ)<k := by omega
  have h1 := Int.emod_nonneg x (ne_of_gt hk')
  have h2 := Int.emod_lt_of_pos x hk'
  have he := Int.emod_add_mul_ediv x k
  have hiff : 0 ≤ x/k+d ∧ x/k+d < k ↔ inside k (x+(k:ℤ)*d) := by
    unfold inside
    constructor
    · rintro ⟨hl,hu⟩
      have hh := mul_nonneg hk'.le hl
      have hh' := mul_nonneg hk'.le (show 0 ≤ (k:ℤ)-1-(x/k+d) by omega)
      constructor <;> linarith only [hh,hh',h1,h2,he]
    · rintro ⟨hl,hu⟩
      constructor
      · by_contra hb
        have := mul_nonpos_of_nonneg_of_nonpos hk'.le (show x/k+d+1≤0 by omega)
        linarith
      · by_contra hb
        have := mul_nonneg hk'.le (sub_nonneg.mpr (le_of_not_gt hb))
        linarith
  rw [← hiff,steps,mem_image]
  constructor
  · rintro ⟨a,ha,ha'⟩
    rw [mem_range] at ha
    omega
  · intro h
    exact ⟨(x/k+d).toNat,mem_range.mpr (by omega),by omega⟩

lemma mem_used (hk : 1 ≤ k) :
    d ∈ used k x ↔ d ≠ 0 ∧ inside k (x+k*d) := by
  rw [used,mem_erase,mem_steps hk]

lemma zero_step (hk : 1 ≤ k) (hx : inside k x) : 0 ∈ steps k x := by
  simpa [mem_steps hk] using hx

lemma sum_used (hk : 1 ≤ k) (hx : inside k x) (F : ℤ → ℤ) :
    (∑ d ∈ used k x, F d) = (∑ d ∈ steps k x, F d)-F 0 :=
  eq_sub_of_add_eq (sum_erase_add _ _ (zero_step hk hx))

lemma extent (hk : 1 ≤ k) (hx : inside k x) (hy : inside k (x+k*d)) :
    -(k:ℤ)<d ∧ d<k := by
  have hp : (0:ℤ)<k := by omega
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;>
    linarith only [hx.1,hx.2,hy.1,hy.2]

lemma nested (hk : 1 ≤ k) (hx : core k j x) (hd : d ∈ steps k x) (hi : i≤j)
    (hj : j ≤ k) :
    core k i (x-((j:ℤ)-i)*d) ∧ d ∈ steps k (x-((j:ℤ)-i)*d) := by
  have he := (mem_steps hk).mp hd
  have hb := extent hk (core_in hx) he
  have hs : (0:ℤ) ≤ (j:ℤ)-i := by omega
  have hu : core k i (x-((j:ℤ)-i)*d) := by
    unfold core at *
    have hh := mul_le_mul_of_nonneg_left (show d≤(k:ℤ)+1 by omega) hs
    have hh' := mul_le_mul_of_nonneg_left (show -(k:ℤ)-1≤d by omega) hs
    constructor <;> linarith only [hx.1,hx.2,hh,hh']
  refine ⟨hu,(mem_steps hk).mpr ?_⟩
  rw [show x-((j:ℤ)-i)*d+k*d=x+((k:ℤ)-(j-i:ℤ))*d by ring]
  exact between (core_in hx) he (by omega) (by omega)

end Erdos176.Center
