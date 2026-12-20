import Erdos176.Grid.Across
import Erdos176.Grid.Rules

/-! The cyclic bounds give a lower bound for the number of failed tests. -/
namespace Erdos176.Grid
open Finset Four Stability Cycle
variable {n k p : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 650000


def initialCount (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :=
  square k (failed w (maincol k f) (initial w))

def laterCount (k : ℕ) (w : ZMod (k+1) → ℤ) (f : ℕ → ℤ) :=
  square k (failed w (maincol k f) (later w))

lemma split_short (w G : ZMod (k+1) → ℤ) :
    square k (crosses w G) =
      square k (shortHit w G)+square k (failed w G (initial w)) := by
  have he (i j) : crosses w G i j = shortHit w G i j+failed w G (initial w) i j := by
    by_cases h : allowed w (i-j) <;> simp [shortHit,failed,crosses,initial,h]
  simp only [square,he,sum_add_distrib]

lemma split_long (w G : ZMod (k+1) → ℤ) :
    3*square k (crosses w G) = square k (mixed w G)+3*square k (failed w G (initial w))+
      square k (failed w G (later w)) := by
  have he (i j) : 3*crosses w G i j = mixed w G i j+3*failed w G (initial w) i j+
      failed w G (later w) i j := by
    by_cases h : allowed w (i-j) <;> by_cases hx : allowed w (step2 (i-j)) <;>
      simp [mixed,shortHit,hit,failed,crosses,initial,later,passes,h,hx] <;> ring
  simp only [square,mul_sum,he,sum_add_distrib]

variable {h : ℕ} {w : ZMod (k+1) → ℤ}

lemma even_need (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) (hh : h%2=0) :
    (k:ℤ)^2 ≤ 16*initialCount k w f + 38*k+7 := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := first_total hp hw ha hg hh
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hl := square_le (short_nonneg w (maincol k f))
  have he := cross_lower safe hk hw
  rw [split_short] at he
  unfold initialCount
  linarith only [hx,hl,he]

lemma joint_need (safe : Safe (k^2) k f) (hk : 1 ≤ k) (hp : k+1=2*h) (hw : binary w)
    (ha : anti w h) :
    (k:ℤ)^2 ≤ 4*(3*initialCount k w f + laterCount k w f) + 28*k+5 := by
  have hg : binary (maincol k f) := fun _ => safe.sign _
  have hx := mixed_total hp hw ha hg
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hl := square_le (mixed_nonneg w (maincol k f))
  have he := cross_lower safe hk hw
  unfold initialCount laterCount
  linarith only [hx,hl,he,split_long w (maincol k f)]


end Erdos176.Grid
