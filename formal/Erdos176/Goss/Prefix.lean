import Erdos176.Goss.Word
import GramArithmetic.Steps

/-!
Extending a byte column never changes a previous factor or a dot product
on a prefix. This permits checking the pivot equations as we go.
-/
namespace Erdos176.Goss.Pivots.Packed
open Finset
set_option maxHeartbeats 650000

lemma length_add (x : Row) (z : Int32) :
    (append x z).size = x.size+4 := by
  change (append x z).data.size = x.data.size+4
  simp only [append,ByteArray.data_push,Array.size_push]

lemma read_byte (x : Row) (z : Int32) {i : USize}
    (hi : i.toNat < x.size) (he : i.toNat < (append x z).size) :
    (append x z).uget i he = x.uget i hi := by
  change (append x z).data[i.toNat]'he = x.data[i.toNat]'hi
  change i.toNat < x.data.size at hi
  simp only [append,ByteArray.data_push]
  rw [Array.getElem_push_lt (by simp only [Array.size_push]; omega),Array.getElem_push_lt (by simp only [Array.size_push]; omega),
    Array.getElem_push_lt (by simp only [Array.size_push]; omega),Array.getElem_push_lt hi]

lemma read_append (x : Row) (z : Int32) {i : USize}
    (h0 : 4 ≤ i) (hx : i.toNat ≤ x.size) (he : i.toNat ≤ (append x z).size) :
    read (append x z) i h0 he = read x i h0 hx := by
  have hh (r : USize) (hr : 1 ≤ r) (hr' : r ≤ 4) : (i-r).toNat < x.size := by
    have hu := USize.le_trans hr' h0
    rw [USize.toNat_sub_of_le i r hu]
    rw [USize.le_iff_toNat_le] at hr hu
    simp only [USize.toNat_one] at hr
    omega
  unfold read
  dsimp only
  rw [read_byte x z (hh 4 (by simp [USize.le_iff_toNat_le]) USize.le_rfl),
    read_byte x z (hh 3 (by simp [USize.le_iff_toNat_le]) (by simp [USize.le_iff_toNat_le])),
    read_byte x z (hh 2 (by simp [USize.le_iff_toNat_le]) (by simp [USize.le_iff_toNat_le])),
    read_byte x z (hh 1 USize.le_rfl (by simp [USize.le_iff_toNat_le]))]

lemma unpack_append (x : Row) (z : Int32) {t : ℕ}
    (ht : 4*(t+1) < 4294967296) (hx : 4*(t+1) ≤ x.size) :
    unpack (append x z) t = unpack x t := by
  have hi := USize.toNat_ofNat_of_lt_32 ht
  have h0 : 4 ≤ USize.ofNat (4*(t+1)) := by rw [USize.le_iff_toNat_le,hi]; simp
  have h1 := hi.trans_le hx
  have h2 : (USize.ofNat (4*(t+1))).toNat ≤ (append x z).size := by
    rw [length_add]; omega
  unfold unpack
  dsimp only
  rw [dif_pos ⟨h0,h2⟩,dif_pos ⟨h0,h1⟩,read_append x z h0 h1 h2]

lemma inner_append (x y : Row) (z : Int32) {t : ℕ}
    (ht : 4*t < 4294967296) (hx : 4*t ≤ x.size) (hy : 4*t ≤ y.size) :
    inner x (append y z) t = inner x y t := by
  rw [inner_mod _ _ _ ht hx (by rw [length_add]; omega),inner_mod _ _ _ ht hx hy]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [unpack_append _ _ (by omega) (by omega)]

lemma inner_self_append (x : Row) (z : Int32) {t : ℕ}
    (ht : 4*t < 4294967296) (hx : 4*t ≤ x.size) :
    inner (append x z) (append x z) t = inner x x t := by
  have hy : 4*t ≤ (append x z).size := by rw [length_add]; omega
  rw [inner_append _ _ _ ht hy hx,inner_mod _ _ _ ht hy hx,inner_mod _ _ _ ht hx hx]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [unpack_append _ _ (by omega) (by omega)]

end Erdos176.Goss.Pivots.Packed
