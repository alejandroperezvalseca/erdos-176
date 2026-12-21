import Erdos176.Sieve.Survivors

/-! An explicit exceptional-set bound, followed by relative density one. -/
namespace Erdos176.Sieve
open Finset
variable {a b d e i j k m n p q r s t u x y z N X Y Z : ℕ}
set_option maxHeartbeats 850000

lemma lower_range (ht : 7≤t) (hN : 2^(400*t)≤N) :
    8≤N ∧ (level t+1)^4≤N+1 ∧ level t^100*t^2≤N := by
  let Z := level t
  have hz : 10000≤Z := level_large ht
  have hu : Z^200 ≤ N := by
    unfold Z level
    rw [← pow_mul,← pow_mul,show t*(2*200)=400*t by ring]
    exact hN
  have h1 : Z≤N := (Nat.le_self_pow (by decide : 200≠0) Z).trans hu
  have hx : Z+1 ≤ Z^2 := by nlinarith only [hz]
  have hq : (Z+1)^4 ≤ N := by
    have hh := Nat.pow_le_pow_left hx 4
    rw [← pow_mul] at hh
    exact hh.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2*4≤200)).trans hu)
  have he : t^2 ≤ Z := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have hh : t^2 ≤ Z^100 := he.trans (Nat.le_self_pow (by decide : 100≠0) Z)
  refine ⟨by omega,hq.trans (Nat.le_succ N),?_⟩
  have hb := Nat.mul_le_mul_left (Z^100) hh
  rw [← pow_add] at hb
  exact hb.trans hu

theorem count_bound (ht : 7≤t) (hN : 2^(400*t)≤N) :
    (exceptions N).card * t^2 ≤ 257*N := by
  obtain ⟨hn,hz,hl⟩ := lower_range ht hN
  have hu := high_count ht hz
  have hs : (exceptions N).filter (fun p => ¬level t^100≤p) ⊆ range (level t^100) := by
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have he := (card_le_card hs).trans (card_range _).le
  have hb := (Nat.mul_le_mul_right (t^2) he).trans hl
  rw [← card_filter_add_card_filter_not (s:=exceptions N) (fun p => level t^100≤p),add_mul]
  omega

theorem proportion_bound (ht : 7≤t) (hN : 2^(400*t)≤N) (hx : N≤2^(800*t)) :
    t*(exceptions N).card ≤ 822400*(pool N).card := by
  have he := count_bound ht hN
  have hh := prime_supply (lower_range ht hN).1 hx
  apply le_of_mul_le_mul_left _ (show 0<t by omega)
  linarith only [he,hh]

theorem density_one (M : ℕ) :
    ∃ B, ∀ N≥B, M*(exceptions N).card ≤ (pool N).card := by
  let a := 7+822400*M
  refine ⟨2^(400*a),fun N hN => ?_⟩
  let t := Nat.log 2 N / 400
  have hx := Nat.le_log_of_pow_le (by decide : 1<2) hN
  have hn : N≠0 := Nat.ne_of_gt ((show 0<2^(400*a) by positivity).trans_le hN)
  have hu : 400*t≤Nat.log 2 N := by unfold t;omega
  have hl : a≤t := by unfold t;omega
  have ht : 7≤t := by unfold a at hl;omega
  have he : 2^(400*t)≤N := (Nat.pow_le_pow_right (by decide) hu).trans (Nat.pow_log_le_self _ hn)
  have hh : N≤2^(800*t) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold t at *;omega)
  have h := proportion_bound ht he hh
  apply le_of_mul_le_mul_left _ (by decide : 0<822400)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by unfold a at hl;omega)).trans h

end Erdos176.Sieve
