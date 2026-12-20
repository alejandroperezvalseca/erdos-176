import Erdos176.Cert.Forms

/-! Interpretation of the certificate. Every value of the input is safe:
sufficient only needs the types of its lists, not that the reader is correct. -/
namespace Erdos176.Cert

def number (s : String) : ℤ := s.toInt?.getD 0

def sparse (n : ℕ) [NeZero n] : List String → Sparse n
  | i :: c :: rest => (pos n (number i).toNat, number c) :: sparse n rest
  | _ => []

def readExtra (n : ℕ) [NeZero n] (s : String) : Term n :=
  match s.splitOn " " with
  | [] => (0,[])
  | w :: rest => (number w, sparse n rest)

def starts (n k : ℕ) :=
  (List.range ((n-1)/(k-1))).flatMap fun d =>
    (List.range (n-(k-1)*(d+1))).map fun a => (a,d+1)

def readCert (n k : ℕ) [NeZero n] (file : String) : List (Term n) :=
  let lines := (file.splitOn "\n").drop 1
  let aps := starts n k
  let rest := lines.drop aps.length
  assemble n k (aps.zip ((lines.take aps.length).map number))
    ((List.range n).zip ((rest.take n).map number))
    ((rest.drop n).map (readExtra n))

theorem from_file (n k : ℕ) [NeZero n] (hk : (k:ℤ)%2 = 1) (file : String)
    (hm : 0 < margin (readCert n k file))
    (f : ℕ → ℤ) (hf : ∀ i, 0 < i → i ≤ n → f i ^ 2 = 1) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ n ∧ 2 ≤ |ap k f a d| := by
  unfold readCert at hm
  exact sufficient k hk _ _ _ hm f hf

end Erdos176.Cert
