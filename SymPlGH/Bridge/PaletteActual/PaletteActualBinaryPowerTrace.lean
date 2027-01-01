module

public import SymPlGH.Bridge.PaletteActual.PaletteActualSquarePowerTrace
public import SymPlGH.Core.NumberFieldPositiveMatrixTracePump
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Width-one physical traces in the source binary matrix convention

The ordered operator matrix reads the initial port as a column; the
source binary matrix reads it as a row. A one-wire assignment is one
domain element, so simultaneous matrix reindexing and transposition
identify their power traces. This is the exact matrix bridge needed to
apply the positive-semidefinite ESS theorem to an actual binary source.
-/

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.UnitEquation
open scoped Matrix Classical ComplexOrder

variable {K : Type} [Field K] {d : ℕ}

end SymPlGH.Bridge
