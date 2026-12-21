import Erdos176.Smooth.Compare
import Erdos176.Mirror.Compare

/-! Parameters for a 32-term average. All tests are evaluated with integer arithmetic. -/
namespace Erdos176.Smooth
open Finset Four Stability Cycle Center
variable {k h i j r L M K : ℕ} {f : ℕ → ℤ} {x y d : ℤ}
set_option maxHeartbeats 950000

set_option maxRecDepth 8192

def weights : List ℕ :=
  [100,92,85,79,73,67,62,57,53,49,45,41,38,35,33,30,
   28,26,24,22,20,19,17,16,15,14,12,12,11,10,9,8]

def coeffU (i : ℕ) : ℤ := weights[i]?.getD 0

def coeffV (M t i : ℕ) : ℤ := if i=0 then 0 else Mirror.probes M t i

def trial (k n : ℕ) :=
  let step (x : ℕ) := (x+n/x)/2
  step (step (step (11*k)))

def under (k n : ℕ) :=
  let x := trial k n
  if x^2 ≤ n then x else if (x-1)^2 ≤ n then x-1 else 0

lemma under_le (k n : ℕ) : (under k n)^2 ≤ n := by
  unfold under
  dsimp only
  split_ifs with h h'
  · exact h
  · exact h'
  · simp

def strength (k j : ℕ) : ℤ :=
  (under k (128*(k+1)*height k j):ℤ)-8*((k:ℤ)+1)-16*j

lemma weights_mass : Residual.mass 32 coeffU = 67316 := by decide
lemma tail_mass : Residual.mass 32 (tail 32 coeffU) = 7155813 := by decide
lemma tail_total : ∑ i ∈ range 32, tail 32 coeffU i = 11229 := by decide

def setup (k M t C : ℕ) : Choice where
  L := 32
  M := M
  u := coeffU
  v := coeffV M t
  w := strength k
  cost := Mirror.bill k M Mirror.repeats (coeffV M t)
  A := 1202
  B := 100*((M:ℤ)-1)
  C := C
  D := 1
  P := 67316
  Q := 7155813
  T := 11229
  mass_u := weights_mass
  mass_b := tail_mass
  sum_b := tail_total

def allocation (g : Choice) (k j : ℕ) : ℤ :=
  if j=1 then g.scale k*g.coeff 1 else
    if j=2 then g.slope k-g.scale k*g.coeff 1 else 0

lemma coeffU_sum : (∑ i ∈ range 32, coeffU i) = 1202 := by decide

lemma coeffV_pos (M t i : ℕ) : 0 ≤ coeffV M t i := by
  unfold coeffV
  split
  · exact le_rfl
  · exact Mirror.probes_nonneg M t i

lemma strength_ok (k j : ℕ) :
    (8*((k:ℤ)+1)+(strength k j+16*j))^2 ≤ 128*((k:ℤ)+1)*height k j := by
  rw [show 8*((k:ℤ)+1)+(strength k j+16*j) =
    (under k (128*(k+1)*height k j):ℤ) by unfold strength;ring]
  exact_mod_cast under_le k (128*(k+1)*height k j)

def valid (k M t C : ℕ) (den : ℤ) (b : ℕ → ℤ) : Prop :=
  8*M ≤ k+1 ∧ Mirror.valid k M ∧
  (setup k M t C).Pass k den b (allocation (setup k M t C) k)

instance (k M t C : ℕ) (den : ℤ) (b : ℕ → ℤ) : Decidable (valid k M t C den b) := by
  unfold valid
  infer_instance

lemma apply_valid {t C : ℕ} {den : ℤ} {b : ℕ → ℤ} (safe : Safe (k^2) k f) (hk : 3 ≤ k)
    (ok : valid k M t C den b)
    (hb : ∀ j, 4*(2*j+2) ≤ k+1 → b j ≤ den*variance k j f) : False := by
  obtain ⟨hm,he,ht⟩ := ok
  have hr (i : ℕ) (hi : i<M) := (he i (mem_range.mpr hi)).2
  refine Choice.exclude _ safe hk ht (fun i => Nat.cast_nonneg _) coeffU_sum
    (coeffV_pos M t) (by simp [setup,coeffV]) ?_
    (Mirror.bound safe (by omega) (by omega : 4*M ≤ k+1) hr (coeffV_pos M t)) ?_
  · intro j hj _
    change j < M at hj
    exact test_floor safe (by omega) (by omega) (strength_ok k j)
  intro j hj
  change j < M at hj
  exact hb j (by omega)

end Erdos176.Smooth
