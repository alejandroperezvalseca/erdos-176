import Erdos176.Goss.Threshold
import Erdos176.PrimeLower
import Erdos176.Cycle.Bound
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Archimedean

/-!
Sharp leading constant and convergence along primes. Only sufficiently large
lengths occur in the proofs, so no native matrix evaluation is needed.
-/
namespace Erdos176
open Filter
open scoped Topology

noncomputable def ratioTwo (k : ℕ) : ℝ := (N₂ k : ℝ) / (k : ℝ)^2

lemma ratioTwo_nonneg (k : ℕ) : 0 ≤ ratioTwo k := by
  unfold ratioTwo
  positivity

lemma ratioTwo_upper {k : ℕ} (hk : 188 ≤ k) : ratioTwo k ≤ 1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  rw [ratioTwo,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast N₂_le (goss_large k hk)

lemma ratioTwo_mersenne {m : ℕ} (hm : 8 ≤ m) : ratioTwo (2^m-1) = 1 := by
  have ht := m.lt_two_pow_self
  have hp : (0:ℝ) < ↑(2^m-1 : ℕ) := by exact_mod_cast (show 0<2^m-1 by omega)
  rw [ratioTwo,N₂_eq_of (fun n => exact_mersenne_large m n hm),Nat.cast_pow]
  exact div_self (by positivity)

/-- The leading constant one is attained arbitrarily far out. -/
theorem limsup_ratioTwo : limsup ratioTwo atTop = 1 := by
  have hu : ∀ᶠ k in atTop, ratioTwo k ≤ 1 :=
    (eventually_ge_atTop 188).mono (fun _ hk => ratioTwo_upper hk)
  refine le_antisymm (limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop ratioTwo_nonneg) hu) ?_
  apply le_limsup_of_le (show IsBoundedUnder (· ≤ ·) atTop ratioTwo from ⟨1,hu⟩)
  intro b hb
  obtain ⟨n,hn⟩ := eventually_atTop.1 hb
  have h := (n+8).lt_two_pow_self
  simpa only [ratioTwo_mersenne (show 8 ≤ n+8 by omega)] using
    hn (2^(n+8)-1) (by omega)

theorem prime_filter_neBot :
    NeBot ((atTop : Filter ℕ) ⊓ 𝓟 {p : ℕ | Nat.Prime p}) :=
  frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

lemma N₂_prime_lower_large (p : ℕ) (hp : Nat.Prime p) (hk : 188 ≤ p) :
    p*(p-1)+2 ≤ N₂ p := by
  exact le_of_not_gt fun h =>
    prime_lower p _ hp (by omega) h (N₂_forces_of (goss_large p hk))

/-- Limit as p tends to infinity through the primes. -/
theorem tendsto_ratioTwo_primes :
    Tendsto ratioTwo (atTop ⊓ 𝓟 {p : ℕ | Nat.Prime p}) (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(1-b))
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (n+188)] with p hp hprime
    have hu := N₂_prime_lower_large p hprime (by omega)
    have hu' : (p:ℝ)*(p-1)+2 ≤ (N₂ p : ℝ) := by
      have hh : (1:ℕ) ≤ p := by omega
      have hh' : (p:ℝ)-1 = ↑(p-1 : ℕ) := by rw [Nat.cast_sub hh,Nat.cast_one]
      rw [hh']
      exact_mod_cast hu
    have hpos : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    have ht : 1/(1-b) < (p:ℝ) := hn.trans_le
      (by exact_mod_cast (show n ≤ p by omega))
    rw [div_lt_iff₀ (by linarith : 0 < 1-b)] at ht
    rw [ratioTwo,lt_div_iff₀ (by positivity)]
    nlinarith only [hu',mul_lt_mul_of_pos_left ht hpos]
  intro b hb
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 188] with p hp _
  exact lt_of_le_of_lt (ratioTwo_upper hp) hb

end Erdos176

#print axioms Erdos176.limsup_ratioTwo
#print axioms Erdos176.prime_filter_neBot
#print axioms Erdos176.tendsto_ratioTwo_primes
