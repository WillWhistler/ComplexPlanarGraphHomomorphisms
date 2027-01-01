module

public import SymPlGH.Problem.Live.LiveBlackHostContourOrder
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.Swept.SweptRegionTrimmedDrawing

/-!
# The placed full live host in its original numbered order

The checked forest grafts identify every step of the actual
host perimeter. Its remaining physical marks follow the inverse
face row, up to the choice of its first mark.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Set SymPlGH PlanarHom MultiGraph PlaneDrawing
open Kasteleyn PlanarityLRRealization PlaneOrientation SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid

end SymPlGH.Source.MapCode
