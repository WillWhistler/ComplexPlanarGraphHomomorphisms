module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessLayoutPrograms

/-!
# The product start and its caps as a costed fold

The layout of the witness (`startBlocksT`, `capsT`) is a fold over the layers from the last
(`layoutStep`); one step grows the state by at most a quadratic expression in the layer and the
layout measure (`layoutStep_size`), so the measured envelope applies (`layoutProg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open Strand

variable {m R : ℕ} [NeZero R] [NeZero m] (idLetter : Fin m)

/-- Bits of a template layer. -/
abbrev layerBitsT (m R : ℕ) : BitEncoding (LayerT m R) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (tlBits m R))

/-- Bits of a layout state. -/
abbrev layoutBits (m R : ℕ) : BitEncoding (List (ℕ × List (TemplateEntry m R)) × List (TemplateEntry m R)) :=
  prodBitEncoding (listBitEncoding (blockBitsT m R)) (tlBits m R)

end SymPlGH.Evaluation.Ordinary.TypedRecord
