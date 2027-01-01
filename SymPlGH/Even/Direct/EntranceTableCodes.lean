module

public import SymPlGH.Even.Direct.EntranceCodes
public import SymPlGH.Even.Direct.Table.TableCodeFamily
public import SymPlGH.Even.Direct.CodeCoordinates

/-!
# The letters and codes of the table of an even datum over one exact overfield

Lemmas 14.21 and 14.24. Over an
exact field `F₀` containing the field of the datum (for the table, the field of the record frame),
the coordinates of the three codes are adjoined first (`exists_overfieldValues`), then the letter
coordinates (`exists_entranceLetters`). The result is one exact conjugation-closed field `K`, the
entrance letters over `K`, the letter side and the code side of the table (`KeyLetters`,
`TableCodes`) and the code passages through every letter, so that `magic_codeBlockOf` and
`crossing_codeBlockOf` give the code blocks of the table.

* `exists_entranceTableCodes`: this data, given the passages of the maximal codes through the
  carriers (`CarrierMaximalCodeReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

omit [Nonempty (Fin q)] in
/-- The entrance code word is a palindrome. -/
theorem entranceCodeWord_rev (c : EntranceCode) : entranceCodeWord c ∘ Fin.rev = entranceCodeWord c := by
  funext i
  cases c <;> fin_cases i <;> rfl

end SymPlGH.Record.Direct
