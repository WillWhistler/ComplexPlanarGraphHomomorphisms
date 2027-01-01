module

public import SymPlGH.Problem.BareFramedLocalPreserved
public import SymPlGH.Problem.BareOddMomentDispatch
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Problem.Fielded.FieldedNonzeroRouting

/-!
# Public evaluation through the even-degree framed language

The original odd moment law dispatches the zero cases. At the
remaining components the marked graph has its original incidence
and degrees, so a program for legal even-degree inputs suffices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Record
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {F L : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (embed : F.K →ₐ[ℚ] L.K)
    (frame : FramedProductData (D.normalizedCompletedPresentation.coefficientExtend embed.toRingHom)
      (D.normalizedCompletedPalette.coefficientExtend embed.toRingHom))
    (entry : ℕ)

private abbrev V (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation
local notation "Local" => frame.residuePalette.phaseLoosened entry
local notation "Public" => D.originalPresentation.symmetricBlockPresentation
local notation "EvenValue" => (fun input : FieldedEvenInput Local => fieldedValue frame.presentation (Subtype.val input))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
