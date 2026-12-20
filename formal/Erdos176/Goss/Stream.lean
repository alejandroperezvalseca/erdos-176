import Erdos176.Goss.Prefix
import Erdos176.Goss.Packed

/-! The success invariant for the online check. Old factors and all dot
products used to obtain them are unchanged when adding a column. -/
namespace Erdos176.Goss.Pivots.Packed
open Finset
set_option maxHeartbeats 650000

def rounds (s : ℤ) (A : Block) (T : Table) (j r : ℕ) (x : Row) : Prop :=
  ∀ i < r, unpack x i =
    nearest (s * A i j - inner (col T i) x i) (unpack (col T i) i)

def ready (s floor : ℤ) (A : Block) (T : Table) (j : ℕ) (x : Row) : Prop :=
  let a := s*A j j - inner x x j - floor
  x.size = 4*(j+1) ∧ squares x (j+1) ≤ limit ∧
  0 < a ∧ a < 2^62 ∧ unpack x j = pivot a ∧ rounds s A T j j x

def completeTo (s floor : ℤ) (A : Block) (T : Table) (m : ℕ) : Prop :=
  T.size = m ∧ ∀ j < m, ready s floor A T j (col T j)

variable {s floor : ℤ} {T : Table} {A : Block} {j : ℕ}

lemma keep_rounds {r : ℕ} {x : Row} (z : Int32)
    (ht : 4*r < 4294967296) (hx : x.size = 4*r)
    (hp : ∀ i < r, (col T i).size = 4*(i+1)) (h : rounds s A T j r x) :
    rounds s A T j r (append x z) := by
  intro i hi
  rw [unpack_append _ _ (by omega) (by omega),
    inner_append _ _ _ (by omega) (by have := hp i hi; omega) (by omega)]
  exact h i hi

lemma extend_sound (hj : 4*j < 4294967296)
    (hp : ∀ i < j, (col T i).size = 4*(i+1)) (fuel i : ℕ)
    (hn : i+fuel = j) (x z : Row) (hx : x.size = 4*i)
    (hv : rounds s A T j i x) (h : extend s A T j fuel i x = some z) :
    z.size = 4*j ∧ rounds s A T j j z := by
  induction fuel generalizing i x with
  | zero =>
    simp only [extend,Option.some.injEq] at h
    subst z
    rw [Nat.add_zero] at hn
    subst i
    exact ⟨hx,hv⟩
  | succ fuel ih =>
    let y := col T i
    let u := nearest (s * A i j - inner y x i) (unpack y i)
    let a := u.toInt32
    let v := append x a
    change (if unpack v i = u then extend s A T j fuel (i+1) v else none) = some z at h
    split at h
    · rename_i he
      refine ih (i+1) (by omega) v ?_ ?_ h
      · rw [show v = append x a from rfl,length_add,hx]; omega
      intro r hr
      have hkeep := keep_rounds a (by omega) hx (fun l hl => hp l (by omega)) hv
      rcases lt_or_eq_of_le (show r ≤ i by omega) with hr'|hr'
      · exact hkeep r hr'
      subst r
      change unpack v i = nearest (s * A i j - inner y v i) (unpack y i)
      rw [he,show v = append x a from rfl,
        inner_append _ _ _ (by omega) (by have : y.size=4*(i+1) := hp i (by omega);omega) (by omega)]
    · contradiction

lemma next_sound (hj : 4*(j+1) < 4294967296)
    (hp : ∀ i < j, (col T i).size = 4*(i+1)) (z : Row)
    (h : nextCol pivot floor s A T j = some z) : ready s floor A T j z := by
  unfold nextCol at h
  split at h
  · contradiction
  · rename_i x he
    have hh := extend_sound (by omega) hp _ _ (zero_add j) _ _ (by rfl)
      (by intro i hi; omega) he
    dsimp only at h
    split at h
    · rename_i ha
      rw [Option.some.injEq] at h
      subst z
      unfold ready
      dsimp only
      rw [inner_self_append _ _ (by omega) hh.1.ge,length_add,hh.1]
      exact ⟨by omega,ha.2.2.2,ha.1,ha.2.1,ha.2.2.1,
        keep_rounds _ (by omega) hh.1 hp hh.2⟩
    · contradiction

lemma col_push {T : Table} {m i : ℕ} (ht : T.size=m) (hi : i < m) (x : Row) :
    col (T.push x) i = col T i := by
  simp [col,Array.getElem?_push,show i < T.size by omega,show i ≠ T.size by omega]

lemma ready_push {m : ℕ} (ht : T.size=m) (hj : j ≤ m) (x z : Row)
    (h : ready s floor A T j x) : ready s floor A (T.push z) j x := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro i hi
  rw [col_push ht (by omega)]
  exact h.2.2.2.2.2 i hi

lemma complete_sound (fuel j : ℕ) (T U : Table)
    (hj : 4*(j+fuel) < 4294967296) (hp : completeTo s floor A T j)
    (h : complete pivot floor s A fuel j T = some U) :
    completeTo s floor A U (j+fuel) := by
  induction fuel generalizing j T with
  | zero =>
    simp only [complete,Option.some.injEq] at h
    subst U
    exact hp
  | succ fuel ih =>
    rw [complete] at h
    split at h
    · contradiction
    · rename_i z he
      rw [show j+(fuel+1)=j+1+fuel by omega]
      refine ih (j+1) (T.push z) (by omega) ?_ h
      refine ⟨by rw [Array.size_push,hp.1],?_⟩
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ j by omega) with hi'|hi'
      · rw [col_push hp.1 hi']
        exact ready_push hp.1 hi'.le _ z (hp.2 i hi')
      subst i
      have hr := next_sound (by omega) (fun i hi => (hp.2 i hi).1) z he
      have hz : col (T.push z) j = z := by simp [col,← hp.1]
      rw [hz]
      exact ready_push hp.1 le_rfl _ z hr

end Erdos176.Goss.Pivots.Packed
