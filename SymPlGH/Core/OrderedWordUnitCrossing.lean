module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# Transparent units of the full mixed words

A product of original atom units passes every code position.
The same point passes separately through both ordered carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

local notation "I[" T "]" => (1 : Matrix T T ℂ)

end SymPlGH.CopyPartition
