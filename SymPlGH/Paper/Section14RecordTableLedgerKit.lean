module

public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# The facts of the table at the kit of the wire system (Lemma 14.34)

At the data of the expansion at the kit (`plusDataKit`, `plusCatalogue`), the facts of the catalogue on the letters of
every program hold (`pieceHyps_kit`), the spelled strings of every program are old words (`plusCatalogue_oldWords`),
the decoders cover the labels of their kinds (`decodersCover_kit`) and there is a label (`labels_pos_kit`). At the
matrix of the datum the laws of the kit at the expansion follow from the reading of the maps `φ_ψ` as the expansion
(`recordKit_laws_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Decision.Even.Exist SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.Paper.Section14RecordKit

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The facts of the catalogue on the letters of a program** at the kit: the words of the program are words of the
letters of the names, which have the dimensions of the table, the wire types are spelled in old letters of them, and
the cups and pairings are genuine. -/
theorem pieceHyps_kit (ws : WordProgram) :
    PieceHyps (plusCatalogue X B V) ws (routeTable X (routeTyping X)).alphabet.dim where
  listed := plusCatalogue_wordsListed X B V ws
  fits a ha := ((catalogueDims X B V).1 a ha).1
  wl a x hx := (catalogueDims X B V).2.1 a x hx
  old a x hx := by
    rw [plusCatalogue_oldNames_eq]
    exact flatLetter_old X B a x hx
  turns := (catalogueDims X B V).2.2

/-- **The decoders of the data of the expansion at the kit cover the labels of their kinds.** -/
theorem decodersCover_kit : (plusDataKit X B V).DecodersCover :=
  plusDataAt_decodersCover X (routeTyping X) (kitExtra X B V)

/-- **The data of the expansion at the kit has a label.** -/
theorem labels_pos_kit : 0 < (plusDataKit X B V).labels :=
  textLabelCount_pos _

/-- **The laws of the kit at the expansion at the matrix of the datum**, from the reading of the maps `φ_ψ` of
Lemma 14.22 as the expansion. -/
theorem recordKit_laws_kit (hφ : Section14RecordKit.DetachedReads X) (r m : ℕ) :
    KitAtLaws (plusCatalogue X (routeBlocks X) (routeBanks X)) (routeTable X (routeTyping X)).alphabet.dim
      (Section14RecordKit.recordKit X r) (routeBlocks X).wl m :=
  Section14RecordKit.recordKit_laws X r
    ⟨fun a ha => (catalogueDims X (routeBlocks X) (routeBanks X)).1 a ha,
      (catalogueDims X (routeBlocks X) (routeBanks X)).2.1, (catalogueDims X (routeBlocks X) (routeBanks X)).2.2⟩
    hφ m

end Kit

end SymPlGH.Paper.Section14Record
