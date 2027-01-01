module

public import SymPlGH.Problem.Cyclic.CyclicFourCyclePassages
public import SymPlGH.Problem.Cyclic.CyclicFramedSignedReader

/-!
# The inverse square carrier crossing its own shore

The genuine square source changes the carrier to the positive
left cut. The mirrored four-cycle crosses the neutral right
strand, and the inverse square source returns to the right cut.
The two neutral spectators keep the original colour at their ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "R'" => one[true]
local notation "g" => inverseSquareFundamentalCurrent Local
local notation "Colour" => Fin q ⊕ Fin q

private def pairPins (s t : Bool) : (Fin q × Fin q) ↪ (Fin 2 → Colour) :=
  ((decoderOutputEmbedding s).prodMap (decoderOutputEmbedding t)).trans (Fin.appendEquiv 1 1).toEmbedding

end SymPlGH.TwoSorted.FramedCyclicPresentation
