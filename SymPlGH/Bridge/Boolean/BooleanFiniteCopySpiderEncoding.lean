module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpider
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize

/-!
# Complete encoding length of a finite-copy spider

The spider uses a fixed finite palette. Its vertex labels therefore have
one uniform encoding bound, while its numeric shape grows linearly with
the number of occurrence ports. This gives a polynomial bound for the
complete raw-backed word, including all vertex labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

/-- One constant determined by the fixed palette and its selected
signature encoding. -/
noncomputable def booleanSpiderEncodingConstant : ℕ :=
  2001 *
    (((2 * paletteSignatureEncodedBound palette signatureEncoding + 5) *
      1001 + 1) ^ 3)

end SymPlGH.Bridge
