import GramArithmetic.Steps

/-!
Native loops for a four-column integer elimination. The verification of
these loops reuses the specification of the single-column checker.
-/
namespace Erdos176.Goss.Pivots.Packed.Batch

structure Counts where
  a : Int64
  b : Int64
  c : Int64
  d : Int64

structure Columns where
  a : Row
  b : Row
  c : Row
  d : Row

@[noinline] def share (y a b c d : @& Row) (n i : USize) (w x z u : Int64)
    (hi : i ≤ n) (hy : n.toNat ≤ y.size) (ha : n.toNat ≤ a.size) (hb : n.toNat ≤ b.size)
    (hc : n.toNat ≤ c.size) (hd : n.toNat ≤ d.size) : Counts :=
  if ho : 4 ≤ i then
    have hh : (i-4).toNat < i.toNat := by
      rw [USize.toNat_sub_of_le i 4 ho]
      rw [USize.le_iff_toNat_le] at ho
      have : (4:USize).toNat = 4 := by simp
      omega
    have hz := USize.le_iff_toNat_le.mp hi
    have hn : i-4 ≤ n := USize.le_iff_toNat_le.mpr (by omega)
    let t := n-(i-4)
    have ht : 4 ≤ t ∧ t.toNat ≤ n.toNat := by
      unfold t
      rw [USize.le_iff_toNat_le,USize.toNat_sub_of_le n (i-4) hn,
        USize.toNat_sub_of_le i 4 ho]
      have : (4:USize).toNat = 4 := by simp
      rw [USize.le_iff_toNat_le] at ho
      omega
    let t0 := (read y t ht.1 (Nat.le_trans ht.2 hy)).toInt64
    let t1 := (read a t ht.1 (Nat.le_trans ht.2 ha)).toInt64
    let t2 := (read b t ht.1 (Nat.le_trans ht.2 hb)).toInt64
    let t3 := (read c t ht.1 (Nat.le_trans ht.2 hc)).toInt64
    let t4 := (read d t ht.1 (Nat.le_trans ht.2 hd)).toInt64
    share y a b c d n (i-4) (w+t0*t1) (x+t0*t2) (z+t0*t3) (u+t0*t4) hn hy ha hb hc hd
  else ⟨w,x,z,u⟩
termination_by i.toNat

def four (y a b c d : @& Row) (i : Nat) : Counts :=
  let n := USize.ofNat (4*i)
  if h : n.toNat ≤ y.size ∧ n.toNat ≤ a.size ∧ n.toNat ≤ b.size ∧
      n.toNat ≤ c.size ∧ n.toNat ≤ d.size then
    share y a b c d n n 0 0 0 0 (USize.le_iff_toNat_le.mpr (Nat.le_refl _))
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else ⟨0,0,0,0⟩

/-- Each multiplication by an entry of the matrix and each prefix dot
product has magnitude at most 2^62-1. Thus the signed difference fits.
The final adjustment uses the same strict comparisons as nearest. -/
def rounded (s corr : Int64) (entry den : Int) : Int :=
  let v := s*Int64.ofInt entry - corr
  let d := Int64.ofInt den
  let rem := 2*(v%d).toInt
  (v/d).toInt + (if rem > den then 1 else 0) - (if rem < -den then 1 else 0)

@[inline] def update (scale : Nat) (s corr : Int64) (entry den : Int) (i : Nat) (x : Row) :
    Option Row :=
  let u := rounded s corr entry den
  let z := append x u.toInt32
  if scale*entry.natAbs ≤ 4611686018427387903 ∧
     -4611686018427387903 ≤ corr ∧ corr ≤ 4611686018427387903 ∧
     0 < den ∧ den < 2147483648 ∧ unpack z i=u then some z else none

/-- Advance four columns against one common completed column at each step. -/
def group (scale : Nat) (s : Int64) (A : Block) (T : Table) (j : Nat) :
    Nat → Nat → Row → Row → Row → Row → Option Columns
  | 0, _, a, b, c, d => some ⟨a,b,c,d⟩
  | fuel+1, i, a, b, c, d => do
    let y := col T i
    let h := four y a b c d i
    let den := unpack y i
    let r0 ← update scale s h.a (A i j) den i a
    let r1 ← update scale s h.b (A i (j+1)) den i b
    let r2 ← update scale s h.c (A i (j+2)) den i c
    let r3 ← update scale s h.d (A i (j+3)) den i d
    group scale s A T j fuel (i+1) r0 r1 r2 r3

def budget (x : @& Row) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc =>
    let u := (unpack x i).natAbs
    budget x i (acc+u*u)

/-- Finish the last zero, one, two or three entries before a diagonal. -/
def finish (root : Int → Int) (floor s : Int) (A : Block) (T : Table) (start r : Nat)
    (work : Row) : Option Table :=
  let j := start+r
  match extend s A T j r start work with
  | none => none
  | some x =>
    let a := s*A j j - inner x x j - floor
    let u := root a
    let z := append x u.toInt32
    if 0 < a ∧ a < 2^62 ∧ unpack z j = u ∧ budget z (j+1) 0 ≤ 4611686018427387903
    then some (T.push z) else none

def bundled (root : Int → Int) (floor s : Int) (A : Block) (left : Nat) :
    Nat → Nat → Table → Option Table
  | 0, j, T => complete root floor s A left j T
  | fuel+1, j, T => do
    let x ← group s.natAbs (Int64.ofInt s) A T j j 0
      (ByteArray.emptyWithCapacity (4*(j+1))) (ByteArray.emptyWithCapacity (4*(j+2)))
      (ByteArray.emptyWithCapacity (4*(j+3))) (ByteArray.emptyWithCapacity (4*(j+4)))
    let T0 ← finish root floor s A T j 0 x.a
    let T1 ← finish root floor s A T0 j 1 x.b
    let T2 ← finish root floor s A T1 j 2 x.c
    let T3 ← finish root floor s A T2 j 3 x.d
    bundled root floor s A left fuel (j+4) T3

def runBlock (root : Int → Int) (floor : Int) (n : Nat) (A : Block) : Bool :=
  let s := chooseScale n A
  decide (0 < s ∧ 4*n < 4294967296) && (bundled root floor s A (n%4) (n/4) 0 #[]).isSome

def confirm (root : Int → Int) (floor : Nat → Int)
    (k : Nat) (u w : Int) (D : Nat → Int) : Bool :=
  let A := cached k (steps k) u w D
  let z := k^2 / 2
  runBlock root (floor (z+1)) (z+1) (plus z A) && runBlock root (floor z) z (minus z A)

end Erdos176.Goss.Pivots.Packed.Batch
