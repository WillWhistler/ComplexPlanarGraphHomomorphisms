module

public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.NativeField.NativeFieldReaderLines

/-!
# The occupied left field range on its mirrored reader lines

The actual mixed reader is carried across the two equal
presentations of the exchanged palette. Its chosen reader
chart contains precisely the normalized range used by the
left decoder, with the same two actions and partner passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeUniformCodeModel (NativeSaturatedProbePair)
open scoped Matrix Classical

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  (C : NativeUniformCodeModel D.transpose.residuePalette false (leftFieldHostColours q)
    D.transpose.presentation.field.complexEmbedding)

local notation "P" => D.transpose.presentation
local notation "R" => D.transpose.residuePalette
local notation "embed" => D.transpose.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord false
local notation "site" => (fun _ : Fin 1 => false)
local notation "colour" => leftFieldHostColours q
local notation "pin" => singleHostNumbering colour
local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.FieldReaderCycle
