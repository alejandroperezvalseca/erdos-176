import Erdos176.Goss.BatchDots

/-! Division and remainder have their mathematical value throughout the
accepted range. Reading the new packed coefficient checks its conversion. -/
namespace Erdos176.Goss.Pivots.Packed.Batch
open Finset
set_option maxHeartbeats 850000

lemma budget_eq (x : Row) (n acc : ℕ) :
    (budget x n acc : ℤ) = acc + ∑ i ∈ range n, (unpack x i)^2 := by
  induction n generalizing acc with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget,ih,Nat.cast_add,Int.natAbs_mul_self,sum_range_succ]
    ring

lemma budget_sound (x : Row) (n : ℕ) (h : budget x n 0 ≤ 4611686018427387903) :
    squares x n ≤ limit := by
  rw [squares_eq,← zero_add (∑ i ∈ range n, (unpack x i)^2),← Nat.cast_zero (R:=ℤ),
    ← budget_eq]
  unfold limit
  omega

lemma rounded_eq (s c d : ℤ) (r : Int64)
    (hc : s.natAbs*c.natAbs ≤ 4611686018427387903)
    (hl : -4611686018427387903 ≤ r) (hu : r ≤ 4611686018427387903)
    (hd : 0 < d) (hd' : d < 2147483648) :
    rounded (Int64.ofInt s) r c d = nearest (s*c-r.toInt) d := by
  rw [← Int.natAbs_mul] at hc
  rw [Int64.le_iff_toInt_le] at hl hu
  have he : (-4611686018427387903 : Int64).toInt = -4611686018427387903 := by decide
  have hf : (4611686018427387903 : Int64).toInt = 4611686018427387903 := by decide
  rw [he] at hl
  rw [hf] at hu
  have h1 : (Int64.ofInt s*Int64.ofInt c-r).toInt = s*c-r.toInt := by
    have hh : Int64.ofInt s*Int64.ofInt c-r=Int64.ofInt (s*c-r.toInt) := by
      rw [Int64.ofInt_sub,Int64.ofInt_mul,Int64.ofInt_toInt]
    rw [hh]
    exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  have h2 : (Int64.ofInt d).toInt = d := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have h3 : Int64.ofInt d ≠ -1 := by
    intro h
    rw [h] at h2
    have : (-1:Int64).toInt = -1 := by decide
    omega
  unfold rounded nearest
  dsimp only
  rw [Int64.toInt_div_of_ne_right _ _ h3,Int64.toInt_mod,h1,h2]

variable {s : ℤ} {T : Table} {A : Block} {j i : ℕ} {x z : Row}

def columnPrefix (s : ℤ) (A : Block) (T : Table) (j r : ℕ) (x : Row) : Prop :=
  x.size = 4*r ∧ rounds s A T j r x

lemma update_sound (hi : 4*i < 4294967296)
    (hp : ∀ l ≤ i, (col T l).size = 4*(l+1)) (hx : columnPrefix s A T j i x)
    (r : Int64) (hr : r.toInt = inner (col T i) x i)
    (hz : update s.natAbs (Int64.ofInt s) r (A i j) (unpack (col T i) i) i x = some z) :
    columnPrefix s A T j (i+1) z := by
  unfold update at hz
  dsimp only at hz
  split at hz
  · rename_i h
    obtain ⟨hc,hl,hu,hd,hp',he⟩ := h
    have ht := rounded_eq s _ _ r hc hl hu hd hp'
    rw [hr] at ht
    rw [Option.some.injEq] at hz
    subst z
    constructor
    · rw [length_add,hx.1];omega
    intro l hli
    rcases lt_or_eq_of_le (show l ≤ i by omega) with hh|hh
    · exact keep_rounds _ hi hx.1 (fun t h => hp t h.le) hx.2 l hh
    subst l
    rw [he,inner_append _ _ _ hi (by rw [hp i le_rfl];omega) hx.1.ge]
    exact ht
  · contradiction

end Erdos176.Goss.Pivots.Packed.Batch
