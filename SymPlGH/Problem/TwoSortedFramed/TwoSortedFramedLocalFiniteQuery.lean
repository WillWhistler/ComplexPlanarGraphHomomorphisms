module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantFiniteQuery
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedWordLabelProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelReduction
public import SymPlGH.Problem.Local.LocalPeriodCorrection
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftReverse

/-!
# Closed local queries for a framed product palette

The balance correction pays the stronger interior degree law.
Compress its resulting mark words in their finite framed families,
then use the closed reverse query supplied by the shift construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}

private abbrev ValueBits := valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.TwoSorted
