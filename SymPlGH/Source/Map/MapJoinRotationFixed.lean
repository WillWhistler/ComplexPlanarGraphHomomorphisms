module

public import SymPlGH.Source.Map.MapVertexDartTransfer

/-!
# Unselected rotation rows survive a corner join

A target swap in a vertex rotation changes only the two selected
source rows.  This form avoids any assumption about a preserved side.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Joining two vertex corners keeps the rotation at every other dart. -/
theorem joinVertexCorners_rotation_eq_of_ne
    (code : MapCode) (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : dart ≠ first) (hsecond : dart ≠ second) :
    (code.joinVertexCorners first second).rotation dart =
      code.rotation dart := by
  change Equiv.swap (code.rotation first) (code.rotation second)
    (code.rotation dart) = code.rotation dart
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    exact hfirst (hwell.1.1 heq)
  · intro heq
    exact hsecond (hwell.1.1 heq)

end SymPlGH.Source.MapCode
