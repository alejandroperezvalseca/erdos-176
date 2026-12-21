import Erdos176.Goss.BatchGroup

/-! A successful run on both reflection blocks proves Goss's bound.
The matrices and the accepted integer conditions are unchanged. -/
namespace Erdos176.Goss.Pivots.Packed.Batch
open Finset
set_option maxHeartbeats 850000

lemma bundled_sound {s floor : ℤ} {A : Block} (left fuel j : ℕ) (T U : Table)
    (hj : 4*(j+4*fuel+left) < 4294967296) (hp : completeTo s floor A T j)
    (h : bundled pivot floor s A left fuel j T = some U) :
    completeTo s floor A U (j+4*fuel+left) := by
  induction fuel generalizing j T with
  | zero =>
    rw [bundled] at h
    simpa using complete_sound left j T U (by omega) hp h
  | succ fuel ih =>
    rw [bundled] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,T0,h0,T1,h1,T2,h2,T3,h3,he⟩ := h
    have hz (v cap : ℕ) : columnPrefix s A T v 0 (ByteArray.emptyWithCapacity cap) :=
      ⟨by rfl,by intro i hi;omega⟩
    obtain ⟨ha,hb,hc,hd⟩ := group_sound (by omega : 4*j < 4294967296)
      (fun l hl => (hp.2 l hl).1) j 0 (zero_add j) _ _ _ _ x
      (hz _ _) (hz _ _) (hz _ _) (hz _ _) hx
    obtain ⟨p0,g0⟩ := finish_sound (r:=0) (by omega) hp ha h0
    obtain ⟨p1,g1⟩ := finish_sound (r:=1) (by omega) p0 (keep_prefix g0 hb) h1
    obtain ⟨p2,g2⟩ := finish_sound (r:=2) (by omega) p1
      (keep_prefix g1 (keep_prefix g0 hc)) h2
    have p3 := (finish_sound (r:=3) (by omega) p2
      (keep_prefix g2 (keep_prefix g1 (keep_prefix g0 hd))) h3).1
    rw [show j+4*(fuel+1)+left=j+4+4*fuel+left by omega]
    exact ih (j+4) T3 (by omega) p3 he

theorem block_sound {n : ℕ} {A : Block} (ha : symmetric n A)
    (h : runBlock pivot (reserve n) n A) :
    ∃ (s : ℤ) (U : Block), Accepted n s A U := by
  simp only [runBlock,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at h
  obtain ⟨⟨hs,hn⟩,T,ht⟩ := h
  have hh := bundled_sound (n%4) (n/4) 0 #[] T (by omega) ⟨rfl,by intro j hj;omega⟩ ht
  rw [show 0+4*(n/4)+n%4 = n by omega] at hh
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

end Erdos176.Goss.Pivots.Packed.Batch

#print axioms Erdos176.Goss.Pivots.Packed.Batch.certify_sound
