module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareMatchedBlocks
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Unitary calibrated blocks of the own passage

For a fixed neutral colour the overlap columns are an orthonormal
basis. The entrywise square chart, the diagonal phase of that
colour, and the original Hadamard matrix give its three factors.
Symmetry in the two neutral colours supplies the second block
resolution on the same carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "K" => D.presentation.field.K
local notation "Emb" => D.presentation.field.complexEmbedding
local notation "N" => Fin q
local notation "H" => D.presentation.block

end SymPlGH.TwoSorted.FramedCyclicPresentation
