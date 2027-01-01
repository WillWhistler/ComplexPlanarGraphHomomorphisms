module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedSignedTensorComparison

/-!
# Degree-selected class moment comparison

Each shore reads its class row at the residue of the actual degree.
A scalar common to every class at that residue factors out once per
vertex. A common edge scalar factors out once per physical occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The residue read at an actual degree on either shore. -/
def degreeResidue (degree : ℕ) : Fin D.period :=
  ⟨degree % D.period, Nat.mod_lt _ D.period_pos⟩

/-- The exact graph scalar from the common edge and shore factors. -/
def degreeResidueFactor (edgeScale : field.K)
    (leftScale rightScale : Fin D.period → field.K) (input : PlaneInput) : field.K :=
  edgeScale ^ input.val.edges.length *
    ((∏ v : Fin input.val.leftVertices, leftScale (D.degreeResidue (input.val.leftDegree v))) *
      (∏ v : Fin input.val.rightVertices, rightScale (D.degreeResidue (input.val.rightDegree v))))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
