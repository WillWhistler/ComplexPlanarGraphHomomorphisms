module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AlgPoint
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImpl

/-!
# Algebraic implementers

Section 17 (the implementer has algebraic entries).

The operator at a position of a word is linear in the blocks of the letter there (`shapeAt_comb`), so a law of a
gate with the units conjugated by an implementer is a family of bilinear equations in the entries of the implementing
matrix and of its inverse, with coefficients the entries of the units and of the gate. When these are algebraic, an
implementer satisfying the equations can be replaced by one with the same block map and algebraic entries satisfying
the same equations (`exists_algebraic_unitImpl`, from `exists_algebraic_bilinear`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
open scoped Kronecker BigOperators

section Shape

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {n : ℕ} (σ : Fin n → L)

end Shape

section Impl

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

end Impl

end SymPlGH.Evaluation.Ordinary.TypedRecord
