module

public import SymPlGH.Problem.Measured.MeasuredRotationPowers
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation

/-!
# Exact midpoint triples in the original track order

The four printed ports of an original midpoint alternate primal
and dual. Each of the theta comparisons has the same rotation sign,
read in its displayed choice of three ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {code : MapCode} (well : code.WellFormed)

private abbrev R := code.checkerboardTrackRows well
private abbrev m := code.pairing
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev primal := checkerboardTrackPrimalDart (code := code)
private abbrev dual := checkerboardTrackDualDart (code := code)

end SymPlGH.Source.MapCode
