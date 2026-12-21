import GramBatch
import Erdos176.Goss.Certification

/-! The shared loop runs forward. Each of its four results agrees with
the old backward loop, including the machine-word semantics. -/
namespace Erdos176.Goss.Pivots.Packed.Batch
open Finset
set_option maxHeartbeats 850000

def sectionSum (x y : Row) (m r : ℕ) :=
  Int64.ofInt (∑ i ∈ range r, unpack x (m+i) * unpack y (m+i))

lemma next_term (x y : Row) (m r : ℕ) :
    sectionSum x y m (r+1) =
      Int64.ofInt (unpack x m)*Int64.ofInt (unpack y m)+sectionSum x y (m+1) r := by
  unfold sectionSum
  rw [sum_range_succ',Nat.add_zero,add_comm _ (unpack _ _ * _),
    Int64.ofInt_add,Int64.ofInt_mul]
  apply congrArg (fun z => Int64.ofInt (unpack x m)*Int64.ofInt (unpack y m)+z)
  apply congrArg Int64.ofInt
  apply sum_congr rfl
  intro i _
  rw [show m+(i+1)=m+1+i by omega]

lemma share_eq (y a b c d : Row) (n i : USize) (r m : ℕ)
    (w x z u : Int64) (hn : n.toNat = 4*(m+r)) (he : i.toNat = 4*r)
    (hi : i ≤ n) (hy : n.toNat ≤ y.size) (ha : n.toNat ≤ a.size) (hb : n.toNat ≤ b.size)
    (hc : n.toNat ≤ c.size) (hd : n.toNat ≤ d.size) :
    share y a b c d n i w x z u hi hy ha hb hc hd =
      ⟨w+sectionSum y a m r,x+sectionSum y b m r,
       z+sectionSum y c m r,u+sectionSum y d m r⟩ := by
  induction r generalizing i m w x z u with
  | zero =>
    have h0 : ¬4 ≤ i := by rw [USize.le_iff_toNat_le];simp [he]
    rw [share,dif_neg h0]
    simp [sectionSum]
  | succ r ih =>
    have h0 : 4 ≤ i := by rw [USize.le_iff_toNat_le,he]; simp
    have hu : (i-4).toNat = 4*r := by
      rw [USize.toNat_sub_of_le i 4 h0,he]
      have : (4:USize).toNat = 4 := by simp
      omega
    have ht : (n-(i-4)).toNat = 4*(m+1) := by
      rw [USize.toNat_sub_of_le n (i-4) (USize.le_iff_toNat_le.mpr (by omega))]
      omega
    have ht0 : 4 ≤ n-(i-4) := by rw [USize.le_iff_toNat_le,ht];simp
    rw [share,dif_pos h0]
    dsimp only
    rw [ih _ (m+1) _ _ _ _ (by omega) hu]
    simp only [next_term,read_eq y _ _ ht ht0 (by omega),read_eq a _ _ ht ht0 (by omega),
      read_eq b _ _ ht ht0 (by omega),read_eq c _ _ ht ht0 (by omega),
      read_eq d _ _ ht ht0 (by omega),Int64.add_assoc]

lemma four_eq (y a b c d : Row) (i : ℕ) (hi : 4*i < 4294967296)
    (hy : 4*i ≤ y.size) (ha : 4*i ≤ a.size) (hb : 4*i ≤ b.size)
    (hc : 4*i ≤ c.size) (hd : 4*i ≤ d.size) :
    (four y a b c d i).a.toInt = inner y a i ∧
    (four y a b c d i).b.toInt = inner y b i ∧
    (four y a b c d i).c.toInt = inner y c i ∧
    (four y a b c d i).d.toInt = inner y d i := by
  let n := USize.ofNat (4*i)
  have he : n.toNat = 4*i := USize.toNat_ofNat_of_lt_32 hi
  have hh : n.toNat ≤ y.size ∧ n.toNat ≤ a.size ∧ n.toNat ≤ b.size ∧
      n.toNat ≤ c.size ∧ n.toNat ≤ d.size := by omega
  have hf : four y a b c d i =
      ⟨sectionSum y a 0 i, sectionSum y b 0 i, sectionSum y c 0 i, sectionSum y d 0 i⟩ := by
    unfold four
    dsimp only
    rw [dif_pos hh,share_eq y a b c d n n i 0 0 0 0 0 (by omega) he]
    simp only [Int64.zero_add]
  rw [hf,inner_mod _ _ _ hi hy ha,inner_mod _ _ _ hi hy hb,
    inner_mod _ _ _ hi hy hc,inner_mod _ _ _ hi hy hd]
  simp only [sectionSum,Nat.zero_add,and_self]

end Erdos176.Goss.Pivots.Packed.Batch
