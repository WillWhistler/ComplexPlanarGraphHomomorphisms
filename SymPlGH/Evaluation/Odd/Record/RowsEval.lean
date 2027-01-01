module

public import SymPlGH.Evaluation.Odd.Record.RowsFull
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank

/-!
# The maps of the row evaluator

Lemma 14.37. A full row of a node at a column `c` collects its rows at all
input indices, in the layout of the banks: input unit index, output unit indices (`FullRow`). The full
rows of a node are computed from those of its children by two fixed maps:
- the composite map (`compMap`): the row of the second map, at the output column of the first, applied
  to the left index;
- the tensor map (`tensMap`): the contraction at a middle block.
`LineExpr` says that every letter of an expression is a line letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The space of full rows: input unit index, output unit indices (left, right). -/
abbrev FullRow := M.UnitIdx × (M.UnitIdx × M.UnitIdx) → L.K

variable {M}

/-- **The composite map**: the row of the second map at the output column, applied to the left index of
the row of the first. -/
def compMap (hsize : ∀ b, 0 < M.size b) (x : M.FullRow) (Y : Fin M.blocks → M.FullRow) : M.FullRow :=
  fun q => ∑ p : M.UnitIdx, Y q.2.2.1 (p,(q.2.1,⟨q.2.2.1,⟨0,hsize q.2.2.1⟩⟩)) * x (q.1,(p,q.2.2))

/-- **The tensor map** at the middle block `c₁`: the contraction of the right index of the first row
with the left index of the second row, read at the input index `(c₁, 0)`. -/
def tensMap (hsize : ∀ b, 0 < M.size b) (c₁ : Fin M.blocks) (x y : M.FullRow) : M.FullRow :=
  fun q => ∑ p : M.UnitIdx, x (q.1,(q.2.1,p)) * y (⟨c₁,⟨0,hsize c₁⟩⟩,(p,q.2.2))

end MoritaLines

/-- Every letter of every word of the expression is a line letter. -/
def LineExpr (M : MoritaLines R laws) : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → Prop
  | _, _, .coupon k => ∀ a ∈ R.signature.input k ++ R.signature.output k, M.isLine a
  | _, _, .id w => ∀ a ∈ w, M.isLine a
  | _, _, .read a => M.isLine a
  | _, _, .comp f g => LineExpr M f ∧ LineExpr M g
  | _, _, .tensor f g => LineExpr M f ∧ LineExpr M g

end SymPlGH.Evaluation.Odd.Record
