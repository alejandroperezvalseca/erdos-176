import GramArithmetic

/-!
Byte-packed signed columns and the native arithmetic used by the faster
matrix replay. The correctness proof accepts an arbitrary table of bytes.
Only the dot product is accumulated in a fixed-width word. Column budgets
are checked separately in unbounded arithmetic.
-/
namespace Erdos176.Goss.Pivots.Packed

abbrev Row := ByteArray
abbrev Table := Array Row

private theorem index_bound (a : Row) (i : USize) (ho : 4 ≤ i) (ha : i.toNat ≤ a.size)
    (r : USize) (hr : 1 ≤ r) (hr' : r ≤ 4) : (i-r).toNat < a.size := by
  have hu := USize.le_iff_toNat_le.mpr
    (Nat.le_trans (USize.le_iff_toNat_le.mp hr') (USize.le_iff_toNat_le.mp ho))
  rw [USize.toNat_sub_of_le i r hu]
  rw [USize.le_iff_toNat_le] at hr hu
  simp only [USize.toNat_one] at hr
  omega

/-- The four bytes ending immediately before byte index i, least significant first. -/
@[inline] def read (a : @& Row) (i : USize) (ho : 4 ≤ i) (ha : i.toNat ≤ a.size) : Int32 :=
  let byte := fun (r : USize) (hl : 1 ≤ r) (hu : r ≤ 4) =>
    (a.uget (i-r) (index_bound a i ho ha r hl hu)).toUInt32
  let a0 := byte 4 (by rw [USize.le_iff_toNat_le]; simp) (by rw [USize.le_iff_toNat_le]; simp)
  let a1 := byte 3 (by rw [USize.le_iff_toNat_le]; simp) (by rw [USize.le_iff_toNat_le]; simp)
  let a2 := byte 2 (by rw [USize.le_iff_toNat_le]; simp) (by rw [USize.le_iff_toNat_le]; simp)
  let a3 := byte 1 (by rw [USize.le_iff_toNat_le]; simp) (by rw [USize.le_iff_toNat_le]; simp)
  (a0 ||| (a1 <<< 8) ||| (a2 <<< 16) ||| (a3 <<< 24)).toInt32

@[inline] def append (a : Row) (x : Int32) : Row :=
  let v := x.toUInt32
  (((a.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def unpack (a : @& Row) (t : Nat) : Int :=
  let i := USize.ofNat (4*(t+1))
  if h : 4 ≤ i ∧ i.toNat ≤ a.size then (read a i h.1 h.2).toInt else 0

@[noinline] def sliced (a b : @& Row) (i : USize) (acc : Int64)
    (ha : i.toNat ≤ a.size) (hb : i.toNat ≤ b.size) : Int64 :=
  if hi : 4 ≤ i then
    have hh : (i-4).toNat < i.toNat := by
      rw [USize.toNat_sub_of_le i 4 hi]
      rw [USize.le_iff_toNat_le] at hi
      have : (4:USize).toNat = 4 := by simp
      omega
    sliced a b (i-4) (acc + (read a i hi ha).toInt64 * (read b i hi hb).toInt64)
      (by omega) (by omega)
  else acc
termination_by i.toNat

def inner (x y : @& Row) (t : Nat) : Int :=
  let n := USize.ofNat (4*t)
  if h : n.toNat ≤ x.size ∧ n.toNat ≤ y.size then
    (sliced x y n 0 h.1 h.2).toInt
  else 0

def col (T : @& Table) (j : Nat) : Row := T[j]?.getD ByteArray.empty

def factor (T : Table) : Block :=
  fun i j => if i ≤ j then unpack (col T j) i else 0

def squares (x : Row) (n : Nat) : Int :=
  accumulate (fun t => let u := unpack x t; u*u) n 0

def difference (s : Int) (A : Block) (T : Table) (i j : Nat) : Int :=
  s * A i j - inner (col T i) (col T j) i

def check (root : Int → Int) (floor : Int) (n : Nat) (s : Int) (A : Block) (T : Table) : Bool :=
  decide (0 < s ∧ 4*n < 4294967296) && (List.range n).all fun j =>
    let x := col T j
    let a := difference s A T j j - floor
    decide (4*(j+1) ≤ x.size ∧ squares x (j+1) ≤ 2^62-1) &&
    decide (0 < a ∧ a < 2^62 ∧ factor T j j = root a) &&
      (List.range j).all fun i =>
        decide (A i j = A j i ∧ factor T i j = nearest (difference s A T i j) (factor T i i))

end Erdos176.Goss.Pivots.Packed
