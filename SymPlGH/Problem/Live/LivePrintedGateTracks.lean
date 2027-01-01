module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# The physical curves at every printed live chart

Read the two original primal rail names and the original black host
name using the dense prefix's crosswalk and pairing row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Set unitInterval PlanarHom.MultiGraph Kasteleyn
open SymPlGH.Algorithm.Pfaffian

/-- The two primal tracks and the black host track of a live flag,
using only its current dense number and the printed prefix tables. -/
def numberedCheckerboardChartTracks (state : NumericCheckerboardScheduleState)
    (black : Bool) (flag : ℕ) : List (ℕ ⊕ ℕ) :=
  let mate := state.1.2.1.2[flag]?.getD 0
  let original (i : ℕ) := state.1.1[i]?.getD 0
  [.inl (original flag),.inl (original mate),.inr (original (if black then flag else mate))]

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

variable {next : MapCode} {nextValid : next.WellFormed} {fresh : NumericCheckerboardScheduleState}
  {nextOrigin : Fin next.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
