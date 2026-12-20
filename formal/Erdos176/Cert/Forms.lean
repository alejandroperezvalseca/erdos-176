import Erdos176.Cert.Check
import Erdos176.Moment

/-! The three types of terms accepted by the verifier. Indices in a sparse vector
are zero-based, whereas arithmetic progressions in the theorem start at one. -/
namespace Erdos176.Cert

variable {n : ℕ} [NeZero n]

def pos (n : ℕ) [NeZero n] (a : ℕ) : Fin n := ⟨a%n,Nat.mod_lt _ (NeZero.pos n)⟩

def signs (n : ℕ) (f : ℕ → ℤ) (i : Fin n) : ℤ := f (i.val+1)

def Valid (x : Fin n → ℤ) (p : Term n) : Prop := p.1 * (lin x p.2)^2 ≤ p.1

def Avoids (n k : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → a+(k-1)*d ≤ n → |ap k f a d| < 2

def apVec (n k a d : ℕ) [NeZero n] : Sparse n :=
  (List.range k).map (fun i => (pos n (a+i*d), (1:ℤ)))

lemma apVec_lin (f : ℕ → ℤ) (k a d : ℕ) (h : a+(k-1)*d < n) :
    lin (signs n f) (apVec n k a d) = ap k f (a+1) d := by
  rw [lin,apVec,List.map_map,← List.sum_toFinset _ List.nodup_range,show (List.range k).toFinset = Finset.range k by ext; simp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have ht := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
  simp only [Function.comp_apply,signs,pos,Nat.mod_eq_of_lt (show a+i*d < n by omega),one_mul]
  rw [show a+i*d+1=a+1+i*d by omega]

lemma apVec_sum (n k a d : ℕ) [NeZero n] :
    ((apVec n k a d).map Prod.snd).sum = (k:ℤ) := by
  simp [apVec, List.map_map, Function.comp_def]

def regular (n k : ℕ) [NeZero n] (data : (ℕ × ℕ) × ℤ) : Term n :=
  let (a,d) := data.1
  if 0 < d ∧ a+(k-1)*d < n then (data.2,apVec n k a d) else (0,[])

def coord (n : ℕ) [NeZero n] (data : ℕ × ℤ) : Term n :=
  (data.2,[(pos n data.1,1)])

omit [NeZero n] in
def extra (data : Term n) : Term n :=
  if data.1 ≤ 0 ∧ (data.2.map Prod.snd).sum % 2 = 1 then data else (0,[])

lemma regular_valid (k : ℕ) (hk : (k:ℤ)%2 = 1) (f : ℕ → ℤ)
    (hx : ∀ i, signs n f i = 1 ∨ signs n f i = -1)
    (ha : Avoids n k f) (data : (ℕ × ℕ) × ℤ) :
    Valid (signs n f) (regular n k data) := by
  obtain ⟨⟨a,d⟩,w⟩ := data
  simp only [regular,Valid]
  split
  next h =>
    have h1 := odd_lower (signs n f) hx (apVec n k a d) (by rwa [apVec_sum])
    have h2 := ha (a+1) d (by omega) h.1 (by omega)
    rw [apVec_lin f k a d h.2] at h1
    have hu : ap k f (a+1) d ^ 2 = 1 := by
      rw [abs_lt] at h2
      have hl : -1 ≤ ap k f (a+1) d := by omega
      have hr : ap k f (a+1) d ≤ 1 := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
    simp [apVec_lin f k a d h.2,hu]
  next => simp

lemma coord_valid (x : Fin n → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) (data : ℕ × ℤ) :
    Valid x (coord n data) := by
  simp [Valid,coord,lin,sign_sq (hx _)]

omit [NeZero n] in
lemma extra_valid (x : Fin n → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) (data : Term n) :
    Valid x (extra data) := by
  unfold extra Valid
  split
  next h =>
    have hu := odd_lower x hx data.2 h.2
    linarith only [mul_nonpos_of_nonpos_of_nonneg h.1 (sub_nonneg.mpr hu)]
  next => simp

def assemble (n k : ℕ) [NeZero n] (aps : List ((ℕ × ℕ) × ℤ))
    (units : List (ℕ × ℤ)) (others : List (Term n)) : List (Term n) :=
  aps.map (regular n k) ++ units.map (coord n) ++ others.map extra

theorem sufficient (k : ℕ) (hk : (k:ℤ)%2 = 1) (aps : List ((ℕ × ℕ) × ℤ))
    (units : List (ℕ × ℤ)) (others : List (Term n))
    (hm : 0 < margin (assemble n k aps units others))
    (f : ℕ → ℤ) (hf : ∀ i, 0 < i → i ≤ n → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ n ∧ 2 ≤ |ap k f a d| := by
  by_contra hb
  have ha : Avoids n k f := by
    intro a d ha hd he
    exact lt_of_not_ge fun h => hb ⟨a,d,ha,hd,he,h⟩
  have hx : ∀ i, signs n f i = 1 ∨ signs n f i = -1 := by
    intro i
    exact sign_of_sq (hf _ (Nat.succ_pos _) i.isLt)
  apply incompatible _ hm (signs n f) hx
  intro p hp
  change Valid (signs n f) p
  simp only [assemble,List.mem_append,List.mem_map] at hp
  rcases hp with ((⟨a,_,rfl⟩|⟨b,_,rfl⟩)|⟨c,_,rfl⟩)
  · exact regular_valid k hk f hx ha a
  · exact coord_valid _ hx b
  · exact extra_valid _ hx c

end Erdos176.Cert
