import Erdos176.Goss.Stream

/-! A successful single-pass calculation implies the square bound. -/
namespace Erdos176.Goss.Pivots.Packed
open Finset
set_option maxHeartbeats 650000

def symmetric (n : ℕ) (A : Block) := ∀ i < n, ∀ j < n, A i j = A j i

lemma check_complete {n : ℕ} {s : ℤ} {T : Table} {A : Block}
    (hs : 0 < s) (hn : 4*n < 4294967296) (ha : symmetric n A)
    (ht : completeTo s (reserve n) A T n) : check pivot (reserve n) n s A T := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    and_assoc]
  refine ⟨hs,hn,?_⟩
  intro j hj
  have hh := ht.2 j hj
  refine ⟨hh.1.ge,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_,?_⟩
  · rw [factor,if_pos (le_refl j)]
    exact hh.2.2.2.2.1
  intro i hi
  refine ⟨ha i (by omega) j hj,?_⟩
  rw [factor,factor,if_pos hi.le,if_pos (le_refl i)]
  exact hh.2.2.2.2.2 i hi

theorem block_sound {n : ℕ} {A : Block} (ha : symmetric n A)
    (h : runBlock pivot (reserve n) n A) :
    ∃ (s : ℤ) (U : Block), Accepted n s A U := by
  simp only [runBlock,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at h
  obtain ⟨⟨hs,hn⟩,T,ht⟩ := h
  have hh := complete_sound n 0 #[] T (by omega) ⟨rfl,by intro j hj;omega⟩ ht
  rw [zero_add] at hh
  exact ⟨_,_,check_sound _ _ _ _ (check_complete hs hn ha hh)⟩

def certify (k : ℕ) :=
  confirm pivot reserve k (2*mult k) (terminal k * mult k) (fun i => diagScale k * raw k i)

theorem certify_sound {k : ℕ} (hk : 3 ≤ k) (ho : k%2=1)
    (ht : certify k) : ForcesTwo (k^2) k := by
  let z := k^2 / 2
  have hmod : k^2%2 = 1 := by rw [Nat.pow_mod,ho]
  have hz : k^2 = 2*z+1 := by unfold z; omega
  have hf (i j : ℕ) (hi : i ≤ z) (hj : j ≤ z) :
      packedBlock k i j = matrix k i j ∧
        packedBlock k i (flip z j) = matrix k i (flip z j) :=
    ⟨packed_eq (by omega) (by omega),packed_eq (by omega) (by unfold flip; omega)⟩
  have hc : Centrosymmetric z (matrix k) := by
    refine weighted_flip hz (by omega) _ _ _ ?_
    intro i hi
    unfold raw
    rw [shape_flip (by omega) ho hz _ _ _ i hi]
  have hs (i j : ℕ) (hi : i ≤ z) (hj : j ≤ z) :
      packedBlock k i j = packedBlock k j i ∧
        packedBlock k i (flip z j) = packedBlock k j (flip z i) := by
    obtain ⟨h1,h2⟩ := hf i j hi hj
    obtain ⟨h3,h4⟩ := hf j i hj hi
    rw [h1,h2,h3,h4]
    exact ⟨matrix_symm _ _ _,(opposite hc i j (by omega) (by omega)).symm.trans
      (matrix_symm _ _ _)⟩
  have ha : symmetric (z+1) (plus z (packedBlock k)) := by
    intro i hi j hj
    obtain ⟨h1,h2⟩ := hs i j (by omega) (by omega)
    simp only [plus,h1,h2,show (i=z ∨ j=z) ↔ (j=z ∨ i=z) from or_comm]
  have hb : symmetric z (minus z (packedBlock k)) := by
    intro i hi j hj
    obtain ⟨h1,h2⟩ := hs i j (by omega) (by omega)
    simp only [minus,h1,h2]
  obtain ⟨hp,hm⟩ := Bool.and_eq_true _ _ |>.mp ht
  obtain ⟨_,_,he⟩ := block_sound ha hp
  obtain ⟨_,_,hd⟩ := block_sound hb hm
  apply of_matrix hk ho
  change Certified z (matrix k)
  refine ⟨_,_,_,_,transfer he ?_,transfer hd ?_⟩
  · intro i hi j hj
    obtain ⟨h1,h2⟩ := hf i j (by omega) (by omega)
    simp only [plus,h1,h2]
  · intro i hi j hj
    obtain ⟨h1,h2⟩ := hf i j (by omega) (by omega)
    simp only [minus,h1,h2]

end Erdos176.Goss.Pivots.Packed
#print axioms Erdos176.Goss.Pivots.Packed.certify_sound
