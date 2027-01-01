module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoPrimalConnectors
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests

/-!
# The original primal connector tracks survive the numbered move

The two opposite roots supply retained terminal flags at the
same after-vertex. Its exact Steiner tree therefore contains
both arms of each used degree-two edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev S := current.componentPermutationSystem valid

end SymPlGH.Source.MapCode
