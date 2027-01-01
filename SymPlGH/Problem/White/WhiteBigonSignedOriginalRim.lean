module

public import SymPlGH.Problem.White.WhiteBigonOriginalRimClearingSchedule
public import SymPlGH.Problem.PlaneOrientation

/-!
# Orient the actual selected white-bigon rim

Changing the disk chart keeps the original gate tracks and their
addresses. The paid cut ports on that same rim admit a matching
oriented common component boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim

open PlanarHom MultiGraph PlaneDrawing Kasteleyn Set PlaneOrientation

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {d : Fin current.dartCount}
  (J : NumberedWhiteBigonGateRim colour well state origin drawn d)

variable {X E : Type} [Finite X] [Fintype E] {G : MultiGraph X E}
  {D : PlaneDrawing G} {chart : Plane ≃ₜ Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {rim : SweptSegmentChart chart J.physicalRimTrace}
  (M : old.SweptWindowSubdivision rim J.chart)

local notation "cutDrawing" => M.cuts.drawing D
local notation "augmented" => PlaneDrawing.sweptWindowAugmentedDrawing cutDrawing J.chart
  (SweptSegmentChart.SweptWindowSubdivision.clear M) (SweptSegmentChart.SweptWindowSubdivision.rimRow M)

end SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim
