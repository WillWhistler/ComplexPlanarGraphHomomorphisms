module

public import SymPlGH.Decision.Compile.Bal.Extra

/-!
# An identity holding at flat matrices

Theorem 45.2 with Lemma 43.2: an identity of the matrix language holds at flat matrices of given
sizes when both sides are well formed with equal sizes and agree on their box (`IdHolds`). The identities at the
matrices of a shape (`Shape.IdOK`) and the pairs of the augmented sentence at an assignment (`Cert.PairHolds`) are
its cases.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-- An identity holds for the flat matrices: both sides are well formed with equal sizes and agree. -/
def IdHolds (mat : ℕ → FM) (rows cols : ℕ → ℕ) (e : List MTok × List MTok) : Prop :=
  ∃ (a b : ℕ) (F G : FM), mres (fOps mat) rows cols e.1 = some (a, b, F) ∧
    mres (fOps mat) rows cols e.2 = some (a, b, G) ∧ fbox a b F = fbox a b G

end SymPlGH.Decision.Compile.Bal.Graded
