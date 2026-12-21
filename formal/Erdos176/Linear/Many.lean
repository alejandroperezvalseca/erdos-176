import Erdos176.Linear.Model
import Erdos176.Linear.Triples

/-! A lower bound for the number of transitions and the multiplicity of each step. -/
namespace Erdos176.Linear
open Finset Four Stability Cycle
variable {n k s t a b d g r p m i j L H : ℕ} {f : ℕ → ℤ}
set_option maxHeartbeats 850000

variable {h : ℕ}

lemma weight_cap (R : Finset (ZMod k)) (h : ℕ) {u : ℕ → ℤ} (hu : ∀ i, 0≤u i) :
    weight R h u ≤ (k:ℤ)*∑ t ∈ range (h-1), u (t+1) := by
  rw [weight,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [sum_const,nsmul_eq_mul]
  have hr : (rows R (t+1)).card ≤ k := by
    exact (card_filter_le _ _).trans (card_range k).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (hu _)

lemma triples_bound (hp : 2*h=k+1) (R : Finset (ZMod k)) : triples R h ≤ (k:ℤ)^2 := by
  have hh := weight_cap R h (u:=fun _ => 1) (fun _ => zero_le_one)
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [sq]
  exact hh.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

lemma weight_nonneg (R : Finset (ZMod k)) (h : ℕ) {u : ℕ → ℤ} (hu : ∀ i, 0≤u i) :
    0 ≤ weight R h u := by
  unfold weight
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu _

lemma triples_nonneg (R : Finset (ZMod k)) (h : ℕ) : 0 ≤ triples R h :=
  weight_nonneg R h (u:=fun _ => 1) (fun _ => zero_le_one)

variable [NeZero k]

lemma Model.three (M : Model k m H h f) : 3≤m := by
  have ht := M.scale.forty
  have hh := M.scale.large
  have hx : (k:ℤ) ≤ (m:ℤ)*H := by exact_mod_cast M.span
  by_contra! h
  have h2 : (m:ℤ)≤2 := by omega
  linarith only [ht,hx,show (1:ℤ)≤H by omega,
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℤ) H)]

theorem Model.many (M : Model k m H h f) :
    (k:ℤ)^2 ≤ 128*(H:ℤ)^4*triples M.R h := by
  have hx : (k:ℤ) ≤ (m:ℤ)*H := by exact_mod_cast M.span
  have hp := mul_le_mul M.pure M.mixed (Nat.cast_nonneg (α:=ℤ) k) (by positivity)
  have he := mul_le_mul hp hx (Nat.cast_nonneg (α:=ℤ) k) (by positivity)
  have hh := boundary_total M.even M.R M.three M.span
  have ht := triples_lower M.even M.R M.length M.starts
  have hl := M.scale.seven
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
  linarith only [he,mul_le_mul_of_nonneg_left hh (show 0≤(H:ℤ)^3 by positivity),
    mul_le_mul_of_nonneg_left ht (show 0≤(k:ℤ)*H^4 by positivity)]

end Erdos176.Linear
