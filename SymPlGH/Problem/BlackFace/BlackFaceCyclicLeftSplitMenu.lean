module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeftRootMenu
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeftSplitter

/-!
# The physical left split at cyclic work indices

The work vectors depend only on the residue of the count. Their
support is unchanged at the wrap because every count uses a
positive power of the class indicator with its inverse phase.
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
    {grade : R.PortCurrent} (perLeft : shoreComponent R false grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (leftSquareRows H) q)
    (inhabited : 0 < q)

private theorem positive_of_period {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega

end SymPlGH.Record
