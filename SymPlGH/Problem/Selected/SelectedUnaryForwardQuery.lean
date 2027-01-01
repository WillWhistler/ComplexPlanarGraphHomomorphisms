module

public import SymPlGH.Problem.Selected.SelectedUnaryInclusion
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Graph-preserving queries to the augmented palette

The encoded word of original marks is relabelled entry by entry.
The original graph code is copied, and its new mark rows use the
same exact coefficient encoding as the old rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SelectedUnaryBank

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "Bits" => valueBitEncoding P.field.toValueCodecPresentation

private abbrev GraphBits := bitizedEncoding encodePlaneInput encodePlaneInput_injective
private abbrev RowBits (n : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding n))

end SymPlGH.TwoSorted.SelectedUnaryBank
