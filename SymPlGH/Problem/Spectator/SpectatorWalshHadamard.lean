module

public import SymPlGH.Problem.Spectator.SpectatorWalshQuotientQueries
public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard
public import SymPlGH.Problem.Spectator.SpectatorExpandedFrame
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryEdgeScale
public import SymPlGH.Problem.TwoSorted.TwoSortedWordResidueEdgeScale

/-!
# The unscaled Walsh core

Orthogonality is a Boolean character sum. Removing the fixed
normalization of the original interaction restores the entry-period
law and leaves the marked palette and its ordered rays intact.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical Matrix BigOperators Kronecker

namespace ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

end ResidueBoundaryGadget

namespace Spectator

open SymPlGH.BooleanBilinear

open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {q entryPeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} (C : FramedCyclicPresentation D entryPeriod)

local notation "Walsh" => walshPresentation C.palette C.tagPeriod
local notation "Unscaled" => (Walsh).edgeScaled C.root
local notation "Value" => valueBitEncoding C.field.toValueCodecPresentation

end Spectator
end SymPlGH.TwoSorted
