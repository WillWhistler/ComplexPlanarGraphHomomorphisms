module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareDiagonalPassage
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# The typed host range of the inverse square carrier

The diagonal inclusion and its genuine mate give the original
diagonal range on the ordered right carrier and dual cut. The
neutral spectator before this pair has its separate through scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "R'" => (fun _ : Fin 1 => true)
local notation "Scope" => Fin q × Fin q
local notation "Emb" => D.presentation.field.complexEmbedding

end SymPlGH.TwoSorted.FramedCyclicPresentation
