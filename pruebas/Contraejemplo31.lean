import Std

/-! Erdős 176. El primo 31 refuta la fórmula p(p−1)+2.
    Archivo autónomo de Lean 4.28.0. Ejecutar con lean Contraejemplo31.lean.
    Solo se usa la biblioteca incluida con Lean. Los índices empiezan en uno. -/
namespace Contraejemplo31

def suma (f : Nat → Int) (a d : Nat) : Nat → Int
  | 0 => 0
  | l+1 => suma f a d l + f (a + l*d)

def fuerza (n k : Nat) : Prop :=
  ∀ f : Nat → Int, (∀ i, 0 < i → i ≤ n → f i = 1 ∨ f i = -1) →
    ∃ a d : Nat, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ n ∧ 2 ≤ (suma f a d k).natAbs

def primo (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ t : Fin p, 2 ≤ t.val → p % t.val ≠ 0

def color (i : Nat) : Int := if (i+31)%32 < 16 then 1 else -1

theorem opuestos (x b : Nat) (h : b%32 = 16) : color (x+b) = -color x := by
  unfold color
  rw [Nat.add_right_comm x b 31,Nat.add_mod (x+31) b 32,h]
  split <;> split <;> omega

theorem partir (a d l r : Nat) :
    suma color a d (l+r) = suma color a d l + suma color (a+l*d) d r := by
  induction r with
  | zero => simp [suma]
  | succ r ih =>
    rw [← Nat.add_assoc,suma,ih,suma,Nat.add_mul,← Nat.add_assoc]
    omega

theorem cancelar (d t : Nat) (h : (t*d)%32=16) (a : Nat) :
    suma color a d (t+t) = 0 := by
  have inv (l : Nat) : suma color (a+t*d) d l = -suma color a d l := by
    induction l with
    | zero => simp [suma]
    | succ l ih =>
      rw [suma,suma,ih,Nat.add_right_comm a (t*d) (l*d),opuestos _ _ h]
      omega
  rw [partir,inv]
  omega

theorem doblar {d l : Nat} (h : ∀ a, suma color a d l = 0) (a : Nat) :
    suma color a d (l+l) = 0 := by
  rw [partir,h,h]
  rfl

theorem bloque (d : Nat) (hd : 0 < d) (hu : d < 32) :
    ∀ a, suma color a d 32 = 0 := by
  have casos : ∀ i : Fin 32, 0 < i.val →
      (16*i.val)%32=16 ∨ (8*i.val)%32=16 ∨ (4*i.val)%32=16 ∨
      (2*i.val)%32=16 ∨ (1*i.val)%32=16 := by decide
  rcases casos ⟨d,hu⟩ hd with h|h|h|h|h
  · exact cancelar d 16 h
  · exact doblar (cancelar d 8 h)
  · exact doblar (doblar (cancelar d 4 h))
  · exact doblar (doblar (doblar (cancelar d 2 h)))
  · exact doblar (doblar (doblar (doblar (cancelar d 1 h))))

theorem evita (n : Nat) (hn : n ≤ 960) : ¬ fuerza n 31 := by
  intro hf
  have signos : ∀ i, 0 < i → i ≤ n → color i = 1 ∨ color i = -1 := by
    intro i _ _
    unfold color
    split <;> simp
  obtain ⟨a,d,ha,hd,he,h⟩ := hf color signos
  have hz := bloque d hd (by omega) a
  change suma color a d 31 + color (a+31*d) = 0 at hz
  have hs : color (a+31*d) = 1 ∨ color (a+31*d) = -1 := by
    unfold color
    split <;> simp
  omega

theorem refutacion : ¬ (∀ p : Nat, primo p → 11 ≤ p → fuerza (p*(p-1)+2) p) := by
  have h31 : primo 31 := by unfold primo;decide
  intro h
  exact evita 932 (by decide) (h 31 h31 (by decide))

end Contraejemplo31

#print axioms Contraejemplo31.refutacion
