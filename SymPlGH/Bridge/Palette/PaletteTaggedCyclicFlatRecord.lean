module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedLabelWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualBinaryPowerTrace
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLast
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
/-!
# The cyclic trace as a flat tag-elimination record

For pure residual/Gaussian tensor channels, the checked cyclic-word
identity supplies the full assignment tensor. Its
canonical prefix marginals sum one tag variable at a time. If the
source proves a common root normalization of the word records and
torsion-flatness of every prefix marginal, the trace has exactly the
`FlatEliminationPresentation` consumed by the one-group
theorem. These are structural source hypotheses, not a premise that
the trace already belongs to a finitely generated group.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.UnitEquation
open scoped Matrix Classical BigOperators Kronecker

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Type} [Fintype X] [Fintype Y]
variable [DecidableEq X] [DecidableEq Y]

end SymPlGH.Bridge
