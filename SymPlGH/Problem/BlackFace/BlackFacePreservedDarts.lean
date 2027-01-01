module

public import SymPlGH.Problem.BlackFace.BlackFaceHubPresentation
public import SymPlGH.Diagram.CodeGlueFoldAllFarPairing
public import SymPlGH.Diagram.CodeSubstitutionInterfaceOrigin
public import SymPlGH.Source.ShapeOrientedInterfaceOutputRotation
/-!
# Original dart addresses outside a face replacement

A face replacement keeps every old dart number and edge. Its
boundary edits can change only the face successors of the original
selected walk. No distinctness of visited vertices is required.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Diagram

/-- A map retains an initial dart range, all edges of that range,
and the face successors at the named live darts. -/
structure RetainsFaceDarts (old current : MapCode) (live : Set (Fin old.dartCount)) : Prop where
  size : old.dartCount ≤ current.dartCount
  pairing : ∀ d : Fin old.dartCount,
    current.pairing (d.castLE size) = (old.pairing d).castLE size
  successor : ∀ d : Fin old.dartCount, d ∈ live →
    current.faceRotation (d.castLE size) = (old.faceRotation d).castLE size

namespace SelectedFaceCollar.OrderedHub

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}
variable {collar : SelectedFaceCollar code plane start} (hub : OrderedHub collar)

end SelectedFaceCollar.OrderedHub
end SymPlGH.Record
