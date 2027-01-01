module

public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentComparison

/-!
# Realizing degree-weighted blocks by proportional colour classes

The scalar comparison reads the literal degrees, including at isolates.
The core and the moments may have common nonzero factors. These factors
are independent of the class assignment and are paid once at each
corresponding edge or vertex.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)

/-- A fixed weighted two-shore block whose vertex rows are read at the
actual degrees. Its input code does not include any marked positions. -/
def degreeWeightedValue {K L R : Type} [CommSemiring K] [Fintype L] [Fintype R]
    (kernel : L → R → K) (left : ℕ → L → K) (right : ℕ → R → K)
    (input : PlaneInput) : K :=
  weightedEdgeTableValue input.val (Classical.choose input.property) (fun _ => kernel)
    (fun v => left (input.val.leftDegree v)) (fun v => right (input.val.rightDegree v))

/-- A proportional-row expansion of a weighted block, up to one edge
scalar and one scalar per shore and residue. -/
structure DegreeMomentRealization {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d) {L R : Type}
    (kernel : L → R → field.K) (left : ℕ → L → field.K) (right : ℕ → R → field.K) where
  leftColour : Fin c ≃ L
  rightColour : Fin d ≃ R
  edgeScale : field.K
  leftScale : Fin D.period → field.K
  rightScale : Fin D.period → field.K
  edgeNonzero : edgeScale ≠ 0
  leftNonzero : ∀ s, leftScale s ≠ 0
  rightNonzero : ∀ s, rightScale s ≠ 0
  core : ∀ i j, D.core i j = edgeScale * kernel (leftColour i) (rightColour j)
  leftMoments : ∀ (s : Fin D.period) i,
    classMoment D.leftClass D.leftPhase i s.val = leftScale s * left s.val (leftColour i)
  rightMoments : ∀ (s : Fin D.period) j,
    classMoment D.rightClass D.rightPhase j s.val = rightScale s * right s.val (rightColour j)
  leftPeriodic : ∀ degree, left (degree % D.period) = left degree
  rightPeriodic : ∀ degree, right (degree % D.period) = right degree

namespace DegreeMomentRealization

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    {D : TwinPhaseCompletionData field l r c d} {L R : Type} [Fintype L] [Fintype R]
    {kernel : L → R → field.K} {left : ℕ → L → field.K} {right : ℕ → R → field.K}
    (C : DegreeMomentRealization D kernel left right)

end DegreeMomentRealization
end SymPlGH.TwoSorted
