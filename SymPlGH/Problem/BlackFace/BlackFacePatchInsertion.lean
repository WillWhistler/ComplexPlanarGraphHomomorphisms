module

public import SymPlGH.Problem.BlackFace.BlackFaceHubPresentation
public import SymPlGH.Diagram.OrderedGadgetInsertionSum
public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Diagram.OrderedGadgetCastPortCountShape
public import SymPlGH.Source.ShapeReverseAllPortsPlanarity

/-!
# Inserting a patch in a selected face

Reflect the local patch before the oriented substitution. The two
boundary reversals cancel, so the input of the patch at each original
occurrence is connected to that very occurrence of the host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget

variable {K : Type} {d n : ℕ}

/-- Geometric reflection, with each local tensor read at the
corresponding reversed tuple. -/
def reflectFacePatch (patch : OrderedGadget K d n) : OrderedGadget K d n where
  shape := patch.shape.reverseAllPorts
  boundaryCount_eq := patch.boundaryCount_eq
  wellFormed := patch.shape.reverseAllPorts_wellFormed patch.wellFormed
  signature := fun vertex => ShapeCode.reverseVertexSignature (patch.signature vertex)

namespace SelectedFaceCollar.OrderedHub

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}
variable {collar : SelectedFaceCollar code plane start} (hub : OrderedHub collar)

variable (patch : OrderedGadget K d (selectedFaceDarts code plane start).length)

end SelectedFaceCollar.OrderedHub
end SymPlGH.Record
