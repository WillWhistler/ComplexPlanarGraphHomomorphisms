module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import SymPlGH.Source.FinRotateFirstReturn
public import PlanarHom.OccurrenceMatchingCycleIncidence

/-!
# Open a literal occurrence cycle at one edge

The two paths between the ends of a selected edge use that edge
and the complementary cycle arc. The first and last occurrences
are named in the original full cycle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn PlanarityLRRealization Set unitInterval SymPlGH.Source.Permutation

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G)

/-- The next position on the literal occurrence cycle. -/
abbrev next (i : Fin c.length) : Fin c.length := finRotate c.length i
/-- The previous position on the literal occurrence cycle. -/
abbrev previous (i : Fin c.length) : Fin c.length := (finRotate c.length).symm i

/-- The exact outgoing dart opposite the final direction of the
preceding edge. -/
abbrev incomingPort (i : Fin c.length) : Dart E :=
  let dart := c.dart (c.previous i)
  (dart.1,!dart.2)

/-- The head of each cycle dart is the next cycle vertex. -/
theorem head_eq_next (i : Fin c.length) : (G.dartPair (c.dart i)).2 = c.vertex (c.next i) := by
  rw [c.head_eq,cycleNext_eq_finRotate]

/-- The tail of the incoming port of each cycle vertex is that vertex. -/
theorem incomingPort_tail (i : Fin c.length) : (G.dartPair (c.incomingPort i)).1 = c.vertex i := by
  rw [dartPair_reverse_fst,c.head_eq_next]
  exact congrArg c.vertex ((finRotate c.length).apply_symm_apply i)

end PlanarHom.MultiGraph.DirectedSimpleCycle
