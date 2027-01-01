module

public import SymPlGH.Core.MixedMatrixMonoidal
public import SymPlGH.Problem.Body.BodyInsertComponent

/-!
# Coefficients of an ordered component insertion

The read at a fixed exterior assignment factors into the old
component read and the read of the inserted component on its own ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedMatrixCategory

open CategoryTheory MonoidalCategory OrderedCoordinateMatrix
open PlanarHom.MultiGraph.BodyContour
open scoped Matrix Kronecker

variable {V A T : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {F : MixedMatrixAlphabet V A}

local notation "C" => MixedMatrixCategory F
local notation "I[" X "]" => MixedMatrixWord.Index V A (MixedMatrixCategory.word X)

end SymPlGH.MixedMatrixCategory
