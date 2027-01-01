module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeftSplitMenu
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicRightRootMenu
public import SymPlGH.Problem.BlackFace.BlackFaceSplitShoreSwap

/-!
# The right physical splitter and its cyclic work action

Shore exchange retains the two ordered class/fine pairs. The
phases and class vector use the columns of the original block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perRight : shoreComponent R true grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (rightSquareRows H) q)
    (inhabited : 0 < q)

private theorem positive_of_period {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega

def transposedSplit (n : ℕ) : CheckerboardSiteSplit (R := R.transpose) false grade.swap n :=
  checkerboardCyclicLeftSplitter R.transpose period wide rightPeriod leftPeriod (grade := grade.swap) perRight n

/-- The right splitter on its original physical colour coordinates. -/
def checkerboardCyclicRightSplitter (n : ℕ) : CheckerboardSiteSplit (R := R) true grade n :=
  swapLeftSiteSplit (R := R) (grade := grade) (transposedSplit R period wide leftPeriod rightPeriod perRight n)

end SymPlGH.Record
