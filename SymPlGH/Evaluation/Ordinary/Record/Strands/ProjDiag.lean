module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily

/-!
# A family between diagonal operators by position

See Lemma 17.27. When every matrix of two families by position is
diagonal, their operators on a word are diagonal (`posOp_diag`), and a family between them, read in Kronecker
coordinates at fitting tuples, is the family scaled by the diagonal entries of the two operators (`kron_projFamily`):
it vanishes at every tuple where one of the projectors does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

section Diag

variable {n : ℕ} {dim : Fin n → ℕ}

end Diag

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Fibre

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)
  {A : Type} {inp out : A → List (Fin n)}

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
