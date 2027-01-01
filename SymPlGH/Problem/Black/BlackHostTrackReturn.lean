module

public import SymPlGH.Problem.Measured.MeasuredRibbonContourReturn
public import SymPlGH.Problem.Live.LiveBlackHostRibbonSource
public import SymPlGH.Source.Checkerboard.CheckerboardForestDartSwap

/-!
# Relate the literal dual track walk to the original face walk

An unused host spoke takes one original face turn. Across a
selected dual edge the track walk visits the two intervening
midpoint ports, then takes the original turn at the opposite
face centre. Neither intervening port is itself a face port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev g := source.rotationPermutation well * source.pairingPermutation well

end SymPlGH.Source.MapCode
