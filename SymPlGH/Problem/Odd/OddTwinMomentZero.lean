module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue

/-!
# Vanishing odd moments of the expanded block

Each original vertex is contracted at its actual degree. A zero
moment on either shore makes every assignment term zero at that
vertex, including when its literal stored degree is a residue.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

/-- The original bipartite graph has even degree at every vertex. -/
def PlaneInput.AllDegreesEven (input : PlaneInput) : Prop :=
  ∀ v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices,
    Even (v.elim input.val.leftDegree input.val.rightDegree)

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- Every twin-class coefficient of an odd-degree source moment
vanishes on both shores. -/
def HasVanishingOddMoments : Prop :=
  (∀ n, Odd n → ∀ i, classMoment D.leftClass D.leftPhase i n = 0) ∧
    (∀ n, Odd n → ∀ j, classMoment D.rightClass D.rightPhase j n = 0)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
