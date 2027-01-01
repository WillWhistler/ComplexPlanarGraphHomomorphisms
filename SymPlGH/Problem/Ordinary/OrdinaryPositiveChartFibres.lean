module

public import SymPlGH.Problem.Ordinary.OrdinaryCommonPositiveChart
public import SymPlGH.Problem.ExactBinaryFrameOperations
public import SymPlGH.Core.AffinePolynomialInfiniteGrid

@[expose] public section

attribute [local simp] Function.swap

/-!
# Physical fibres of positive tables in the ordinary component

The two physical Gram matrices are positive symmetric tests in
the same component. Their common chart makes the squared distance
between rows or columns in one cube fibre zero.
-/

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor tensor_diag)
open scoped Classical BigOperators Matrix

variable {q k d : ℕ}

variable (P : Presentation q) [Nonempty (Fin q)]

namespace TwinSplitDatum

variable {P} {m : ℕ} (D : TwinSplitDatum P m)

end TwinSplitDatum

end SymPlGH.GHStatement
