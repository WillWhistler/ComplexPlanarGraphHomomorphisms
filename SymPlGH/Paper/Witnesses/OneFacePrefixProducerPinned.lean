module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducer
public import SymPlGH.Paper.Witnesses.OneFaceScheduleValue
public import SymPlGH.Paper.Witnesses.OneFaceScheduleProgram

/-!
# One face suffices: the colour prefix sums

The one-face criterion of Section 48. If the pinned value `Z_M(G; τ)` of connected
plane graphs with prescribed colours at vertices of one face is computed in
polynomial time, then for every coordinate `j` the prefix sums of the colour
weights `[D₀ D^|E| ∏ M]_j` are computed in polynomial time, in a
polynomial-time reading order: the components one after another, each read
along the dual-tree schedule of its genus-zero rotation system.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.GHStatement

/-- **Colour prefix sums from pinned one-face evaluation** (Section 48): pinned one-face evaluation gives, for every
coordinate, a polynomial-time reading order and polynomial-time prefix sums of the colour weights in that
order. -/
def colourPrefixProgramOfPinned {q : ℕ} (P : Presentation q) (h : PinnedOneFaceEvaluation P)
    (j : Fin P.field.dimension) : ColourPrefixProgram P j :=
  colourPrefixProgramOfSchedule P j schedulePrograms stage_face_spec stage_value_spec schedule_read_spec
      h

end SymPlGH.Paper.Witnesses
