module

public import SymPlGH.Core.Native.NativeBodyTreeAttach
public import SymPlGH.Core.MixedMatrixMonoidal

/-!
# Read a genuine rooted tree attachment on its original cuts

The branch is bent by its supplied evaluation. Its two exact
matrix entries are contracted at that leg; all other factors
keep their original positions in the parent and child words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedMatrixCategory

open CategoryTheory MonoidalCategory ExactPairing
open NativeOwner OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {F : MixedMatrixAlphabet V A}

local notation "C" => MixedMatrixCategory F
local notation "I[" X "]" => MixedMatrixWord.Index V A (MixedMatrixCategory.word X)

end SymPlGH.MixedMatrixCategory
