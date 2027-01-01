module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalInterpolation
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Two literal right binary resources for Cai–Fu Lemma 5.3

The first appended symbol is unit right equality; the second is the
unit double-one tensor. Both are genuine planar palette corollas. The
paid diagonal interpolation removes both labels, for all occurrences,
from the fixed doubly extended palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

noncomputable section

/-- The presentation with one marked right diagonal. -/
def caiFuLemma53OneMarked (P : Presentation 2) : Presentation 2 :=
  caiFuMarkedRightDiagonalPresentation P 1 1

/-- The presentation with two marked right diagonals. -/
def caiFuLemma53TwoMarked (P : Presentation 2) : Presentation 2 :=
  caiFuMarkedRightDiagonalPresentation (caiFuLemma53OneMarked P) 0 1

/-- Equal signatures have equal tables after casting the arity. -/
theorem caiFuLemma53MarkedSignature_cast
    {F : Type} (first second : Statement.Signature F 2)
    (h : first = second) (bits : Fin second.arity → Fin 2) :
    first.table (bits ∘ Fin.cast (congrArg Statement.Signature.arity h)) =
      second.table bits := by
  cases h
  rfl

end

end SymPlGH.Bridge
