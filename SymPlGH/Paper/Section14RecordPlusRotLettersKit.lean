module

public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# The letters of the rotations at the kit (Section 14.10, 'The expansion of the closed diagram')

At the catalogue of the expansion at the kit the transports keep the bank currents and the bank currents are letters
of the catalogue (`plusCatalogue_bankClosed`), and the letters of the wire types are old letters
(`plusCatalogue_wiresOld`): the facts by which the maps of the rotations expand port by port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.CopyPartition

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The transports of the catalogue at the kit keep the bank currents**, which are letters of the catalogue. -/
theorem plusCatalogue_bankClosed : (plusCatalogue X B V).BankClosed := by
  intro Y M hM
  refine ⟨trW_bank X Y hM, ?_⟩
  show (M, false) ∈ nameLetters (routeKeyData X (routeTyping X)).names
  exact mem_nameLetters.mpr (bank_name X (routeTyping X) hM)

/-- **The letters of the wire types of the kit are old letters.** -/
theorem plusCatalogue_wiresOld : (plusCatalogue X B V).WiresOld :=
  fun a b hb => flatLetter_old X B a b hb

end SymPlGH.Paper.Section14Record
