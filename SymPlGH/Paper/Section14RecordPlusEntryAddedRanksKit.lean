module

public import SymPlGH.Paper.Section14RecordPlusEntryLegAuxKit

/-!
# No readout wire has the string of the legs of an equality tensor (Section 14.10; Lemma 14.37)

When the strings of the wires of the listed readouts are words of old letters and the colours are no old letters, no
readout wire has the string of the two target legs of an equality tensor of three legs (`readoutWire_ne_colours`); at
the kit both hypotheses hold (`plusCatalogue_readoutWire_ne_colours`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-- **No readout wire has the string of the two target legs of an equality tensor of three legs**, when the readout
wires are words of old letters and the colours are no old letters. -/
theorem readoutWire_ne_colours {P : PlusData} (Cat : PlusCatalogue P) (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames) (s : Bool) (k : ℕ) :
    Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false] := by
  intro h
  have ha := hwire s k (Cat.colourLetter s false) (by rw [h]; simp)
  simp only [PlusCatalogue.colourLetter, Bool.false_eq_true, ↓reduceIte] at ha
  exact hcol s ha

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **At the kit no readout wire has the string of the two target legs of an equality tensor of three legs.** -/
theorem plusCatalogue_readoutWire_ne_colours (s : Bool) (k : ℕ) :
    (plusCatalogue X B V).wl ((plusCatalogue X B V).readoutWire s k) ≠
      [(plusCatalogue X B V).colourLetter s false, (plusCatalogue X B V).colourLetter s false] :=
  readoutWire_ne_colours _ (plusCatalogue_colour_not_old X B V) (plusCatalogue_readoutWire_old X B V) s k

end SymPlGH.Paper.Section14Record
