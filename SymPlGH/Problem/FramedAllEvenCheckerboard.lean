module

public import SymPlGH.Problem.FramedEvenEvaluator
public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard

/-!
# The checkerboard oracle route on the original all-even branch

The symmetric block first dispatches into its original bipartite
components. The zero of each odd-degree component follows from a
vanishing source moment. Each even component retains its original
rotation and degree through the finite framed translation and the
native checkerboard compiler. Recovery uses the original value basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {F L : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (embed : F.K →ₐ[ℚ] L.K)
    (frame : FramedProductData (D.normalizedCompletedPresentation.coefficientExtend embed.toRingHom)
      (D.normalizedCompletedPalette.coefficientExtend embed.toRingHom))
    {entry : ℕ} (C : FramedCyclicPresentation frame entry)
    (positive : 0 < q) (vanish : D.HasVanishingOddMoments)
    (conj : L.K →+* L.K)
    (compatible : ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z))
    (leftChart : FieldReaderClassChart conj (leftSquareRows frame.presentation) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows frame.presentation) q)

private abbrev V (E : ExactFieldPresentation) : SymPlGH.BitEncoding E.K := valueBitEncoding E.toValueCodecPresentation
local notation "Local" => FramedCyclicPresentation.localPalette frame entry
local notation "Public" => D.originalPresentation.symmetricBlockPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
