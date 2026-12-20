import Erdos176.Cert.Read

/-! A finite criterion for the exact threshold, with a matching example. -/
namespace Erdos176
open Cert

def ForcesTwo (n k : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ i, 0 < i → i ≤ n → f i ^ 2 = 1) →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ n ∧ 2 ≤ |ap k f a d|

def witness (k i : ℕ) : ℤ :=
  if (i-1)%k = 0 then (if (i-1)/k%2 = 0 then 1 else -1)
  else if (i-1)%k ≤ k/2 then 1 else -1

def sumTrial (k a d : ℕ) : ℤ :=
  ((List.range k).map (fun i => witness k (a+i*d))).sum

lemma sumTrial_eq (k a d : ℕ) : sumTrial k a d = ap k (witness k) a d := by
  rw [sumTrial,← List.sum_toFinset _ List.nodup_range,
    show (List.range k).toFinset = Finset.range k by ext; simp]
  rfl

theorem exact_of_check (k N : ℕ) (hN : 0 < N) (hk : 2 ≤ k)
    (lo : ∀ a : Fin N, ∀ d : Fin ((N-1)/(k-1)+1), 0 < a.val → 0 < d.val →
      a.val+(k-1)*d.val < N → |sumTrial k a.val d.val| < 2)
    (hi : ForcesTwo N k) (n : ℕ) : ForcesTwo n k ↔ N ≤ n := by
  constructor
  · intro h
    by_contra hb
    have hw : ∀ i, 0 < i → i ≤ n → witness k i ^ 2 = 1 := by
      intro i _ _
      unfold witness
      split_ifs <;> decide
    obtain ⟨a,d,ha,hd,he,hu⟩ := h (witness k) hw
    have hd' : d ≤ (N-1)/(k-1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm]
      omega
    rw [← sumTrial_eq] at hu
    exact (not_lt_of_ge hu) (lo ⟨a,by omega⟩ ⟨d,by omega⟩ ha hd (by dsimp; omega))
  intro hn f hf
  obtain ⟨a,d,ha,hd,he,hu⟩ := hi f (fun i h1 h2 => hf i h1 (by omega))
  exact ⟨a,d,ha,hd,le_trans he hn,hu⟩

end Erdos176
