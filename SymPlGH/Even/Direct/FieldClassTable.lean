module

public import SymPlGH.Even.Direct.FieldCurrentKeys
public import SymPlGH.Even.Direct.FieldClassMatched
public import SymPlGH.Problem.Native.NativeSelectedFieldBank

/-!
# The field class is matched on the letter of its field current

Lemmas 14.13 and 14.21 (Lemma 14.13). A right
field of state charge `c` is decoded with the units `b := 1`, `a := 1 - c`. Its conjugate field current is a label `x`
of `Bank_L` (Lemma 14.13), and the letter of the key `fieldCurrentKey false x u` (`u` the source `1 - c`) carries the
restriction of the mixed cable of the crossings at `u` and `1`. On the class range of the field that restriction is
the right passage of the field packet, whose copied column fixes the class vector of the colour `y` at `y` and kills
it at every other colour. So the compression of the placed field column (the normalized conjugate row of the class
of `y`) by the letter coordinates is a matched vector of the letter in the table.

* `fieldColumn`: the placed field column of a colour on the physical word of a current.
* `EvenTableLetters.fieldClass_matched_table`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped BigOperators Matrix Classical

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "pins" => physicalChannelNumbering LC

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

local notation "R" => D.residuePalette
local notation "H" => Matrix.of (fun x y => embed (D.presentation.block x y))
local notation "host" => neutralChannelWord false

end EvenTableLetters

end SymPlGH.Record.Direct
