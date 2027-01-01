module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoForwardedHost

/-!
# Transfer the measured old word at the selected host cut

The word interval and the two host controls determine one new
fringe handle. The programme uses the same appended word table
and keeps every earlier address and word binding.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedRedexCollar

open Set PlanarHom.MultiGraph Kasteleyn PlaneDrawing
open SymPlGH SymPlGH.NativeOwner SymPlGH SymPlGH.Record

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {selected common : SelectedSubgraph G} {location : Dart E → Plane} {filled region : Set Plane}
  (B : OrderedRedexCollar D selected common location filled region)

attribute [local irreducible] degreeTwoStepMeasuredHostReplayProgram degreeTwoStepHostRosterProgram
  degreeTwoStepFollowingHostProgram degreeTwoStepAnchorProgram

end PlanarHom.MultiGraph.OrderedRedexCollar
