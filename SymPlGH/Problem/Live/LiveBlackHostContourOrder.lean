module

public import SymPlGH.Problem.Black.BlackHostTrackReturn
public import SymPlGH.Problem.White.WhiteBigonOriginalHostRows
public import Mathlib.Data.List.NodupEquivFin

/-!
# Identify the measured contour word of a live black host

The printed original rotations and the two rails of each old
forest edge determine the first return of its thickened tree.
Filtering its remaining ports to the live ones gives the inverse
face cycle, with its original directed names.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval

end PlanarHom.MultiGraph.BasedRimWord

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom MultiGraph Set PlaneDrawing Kasteleyn PlanarityLRRealization

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid

end SymPlGH.Source.MapCode
