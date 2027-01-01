module

public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionIncidence
public import SymPlGH.Core.UnitIncidenceColouring

/-!
# Semantics of the fixed-palette dart expansion

The trivalent left rows choose one spin per dart. Binary equality rows
enforce rotation invariance; paired-edge interaction rows impose the
Potts edge weight. This file identifies the resulting Holant with the
named proper-colouring count at weight `-1`.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Problem
open scoped Classical BigOperators

/-- Locate a dart's trivalent left row in the expansion. -/
noncomputable def dartRowIndex (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    Fin (dartExpansionCode input).left.length :=
  Fin.cast (dartExpansionCode_left_length input).symm dart

/-- The row at a dart's index is its dart row. -/
@[simp] theorem get_dartRowIndex (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartExpansionCode input).left.get (dartRowIndex input dart) =
      dartLeftRow input dart := by
  simp only [dartExpansionCode, List.get_ofFn, dartRowIndex]
  congr 1

end SymPlGH.Problem.Potts
