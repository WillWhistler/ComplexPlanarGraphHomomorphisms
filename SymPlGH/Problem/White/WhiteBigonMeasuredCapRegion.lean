module

public import SymPlGH.Problem.White.WhiteBigonNumberedGateRim
public import SymPlGH.Problem.Swept.SweptPaidCapContour

/-!
# Read the genuine old cap component in the selected numbered white disk

The directed rim cycle supplies the contact chart's physical
indices. A marked original old site chooses its own component
after the chronological cuts, then its true old cap word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim

open PlanarHom MultiGraph PlaneDrawing Kasteleyn Set unitInterval BodyContour SymPlGH

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {d : Fin current.dartCount}
  (J : NumberedWhiteBigonGateRim colour well state origin drawn d)

/-- The physical trace at this original rim occurrence. -/
def physicalRimTrace (i : Fin J.cycle.length) : Set Plane :=
  range (drawn.curve (J.cycle.dart i).1)

variable {X E : Type} [Finite X] [Fintype E]
  {G : MultiGraph X E} {D : PlaneDrawing G} {chart : Plane ≃ₜ Plane}

variable (old : SweptSegmentChart chart (fun e : E => range (D.curve e)))
  (rim : SweptSegmentChart chart J.physicalRimTrace)

variable [DecidableEq E]

end SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim
