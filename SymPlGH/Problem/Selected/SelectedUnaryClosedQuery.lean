module

public import SymPlGH.Problem.Selected.SelectedUnarySeed
public import SymPlGH.Problem.Placed.PlacedUnaryProduct
public import SymPlGH.Problem.Placed.PlacedUnaryMacroQuery
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedWordLabelProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelReduction
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Evaluate the full augmented word language through the original palette

First fold each arbitrary mark word to one label of the finite
product roster. One original macro query evaluates the result.
Both stages use the same exact coefficient encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev valueBits (F : ExactFieldPresentation) : SymPlGH.BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R) (roots : ProductRootResources A.presentation)

local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product A roots)
local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product A roots)
local notation "VBits" => valueBits P.field

end PlacedUnaryPalette

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R)

end SelectedUnaryBank
end SymPlGH.TwoSorted
