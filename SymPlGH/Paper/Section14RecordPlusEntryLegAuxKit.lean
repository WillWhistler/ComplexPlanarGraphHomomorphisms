module

public import SymPlGH.Paper.Section14RecordPlusEntryLegAux
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue

/-!
# The colours and the readout wires of the catalogue at the kit (Section 14.10, Lemma 14.46)

At the catalogue of the expansion at the kit, the colours are the strands, which are no old letters
(`plusCatalogue_colour_not_old`), and the strings of the wires of the listed readouts are words of old letters
(`plusCatalogue_readoutWire_old`): the hypotheses of `Record.bwdLegWalk_found` on the catalogue.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The colours of the catalogue at the kit are no old letters**: they are the strands. -/
theorem plusCatalogue_colour_not_old (s : Bool) :
    ((plusCatalogue X B V).colour s).1 ∉ (plusCatalogue X B V).oldNames :=
  (routeStrand_names X (routeTyping X) s).2

/-- **The strings of the wires of the listed readouts of the catalogue at the kit are words of old letters.** -/
theorem plusCatalogue_readoutWire_old (s : Bool) (k : ℕ) :
    ∀ a ∈ (plusCatalogue X B V).wl ((plusCatalogue X B V).readoutWire s k), a.1 ∈ (plusCatalogue X B V).oldNames :=
  fun a ha => flatLetter_old X B (B.block s k, false) a ha

end SymPlGH.Paper.Section14Record
