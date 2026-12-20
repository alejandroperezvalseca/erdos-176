import Erdos176.Cert.Read

/-! Erdős 176 at k = 19, threshold 2. The finite computations use native_decide.
See Cert.sufficient for the soundness argument with no native computation. -/
namespace Erdos176
open Cert

def witness19 (i : ℕ) : ℤ :=
  if (i-1)%19 = 0 then (if (i-1)/19%2 = 0 then 1 else -1)
  else if (i-1)%19 ≤ 9 then 1 else -1

def sum19 (a d : ℕ) : ℤ :=
  ((List.range 19).map (fun i => witness19 (a+i*d))).sum

lemma sum19_eq (a d : ℕ) : sum19 a d = ap 19 witness19 a d := by
  rw [sum19,← List.sum_toFinset _ List.nodup_range,
    show (List.range 19).toFinset = Finset.range 19 by ext; simp]
  rfl

lemma check343 : ∀ a : Fin 344, ∀ d : Fin 20, 0 < a.val → 0 < d.val →
    a.val+18*d.val ≤ 343 → |sum19 a.val d.val| < 2 := by
  native_decide

theorem lower19 : (∀ i, 0 < i → i ≤ 343 → witness19 i ^ 2 = 1) ∧ Avoids 343 19 witness19 := by
  constructor
  · intro i _ _
    unfold witness19
    split_ifs <;> decide
  intro a d ha hd he
  change a+18*d ≤ 343 at he
  rw [← sum19_eq]
  exact check343 ⟨a,by omega⟩ ⟨d,by omega⟩ ha hd he

def certificate19 : String := include_str "../../resultados/cota19paridad.txt"

set_option maxHeartbeats 0 in
theorem check344 : margin (readCert 344 19 certificate19) = 2526375150058 := by
  native_decide

theorem upper19 (f : ℕ → ℤ) (hf : ∀ i, 0 < i → i ≤ 344 → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+18*d ≤ 344 ∧ 2 ≤ |ap 19 f a d| :=
  from_file 344 19 (by decide) certificate19 (by rw [check344]; decide) f hf

def ForcesTwo (n k : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ i, 0 < i → i ≤ n → f i ^ 2 = 1) →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ n ∧ 2 ≤ |ap k f a d|

theorem exact19 (n : ℕ) : ForcesTwo n 19 ↔ 344 ≤ n := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨a,d,ha,hd,he,hu⟩ := h witness19
      (fun i h1 h2 => lower19.1 i h1 (by omega))
    exact (not_lt_of_ge hu) (lower19.2 a d ha hd (by omega))
  intro hn f hf
  obtain ⟨a,d,ha,hd,he,hu⟩ := upper19 f (fun i h1 h2 => hf i h1 (by omega))
  exact ⟨a,d,ha,hd,le_trans he hn,hu⟩

end Erdos176

#print axioms Erdos176.Cert.sufficient
#print axioms Erdos176.exact19
