module

public import SymPlGH.Problem.PlaneOccurrenceArc
public import Schoenflies.AccessibleJoin
public import Schoenflies.JordanClosed

/-!
# An ambient chart matching accessible arcs and their original ends

A return arc closes each curve for the relative Jordan–Schoenflies
theorem. Matching parameters on the two completed loops keeps their
designated halves and both original endpoints aligned.
-/

@[expose] public section

noncomputable section

namespace Schoenflies

open Set unitInterval

end Schoenflies
