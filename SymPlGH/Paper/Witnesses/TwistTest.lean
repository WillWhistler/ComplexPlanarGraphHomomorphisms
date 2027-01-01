module

public import SymPlGH.Paper.Witnesses.TwistTestProgram
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgram

/-!
# Pinned one-face evaluation of the twist sheet

A sorted test for the one-face theorem of Section 48: when the
two-power edge is the twist of Section 49 with twin bits, the
one-face algorithm of Section 49 evaluates the sorted sheet with
arbitrarily many pins on one face.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement

/-- **Pinned one-face evaluation of the twist sheet** (Section 48,
with Section 49). For every exact field and every edge scalar
`c`, the pinned value of the sorted sheet of the block
`c · (-1)^(u+v) H(a, b)` of the twist `H` of order sixteen with twin bits is
computed in polynomial time, for any number of prescribed colours at
vertices of one face. -/
theorem pinnedSheetEvaluation_sorted_twist16 (F : ExactFieldPresentation) (c : F.K) :
    PinnedSheetEvaluation (.sorted F fun r s => c * (twistTwinBlock r s : F.K)) :=
  pinnedSheetEvaluation_twist_of_evaluator F c
    SymPlGH.Paper.RealHadamard.cofacialPinnedTwist_polytime

end SymPlGH.Paper.Witnesses
