module

public import SymPlGH.Core.GroupedReferenceProductSupport
public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Support and specialness of the three-code reference

Each mixed exchange carries both of its regular projections.
The ordered second and third interval keep their respective
positions when the first interval passes them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker Matrix

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

local notation "I[" T "]" => (1 : Matrix T T ℂ)

end SymPlGH.CopyPartition
