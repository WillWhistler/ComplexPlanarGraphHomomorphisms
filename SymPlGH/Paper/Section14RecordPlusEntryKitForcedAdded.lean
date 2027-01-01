module

public import SymPlGH.Paper.Section14RecordPlusEntryKitForced

/-!
# The forced coupons of the kit at the added readers (Section 14.10; Lemma 14.37)

At the kit the inclusion of a bank wire in its own orientation and the equality tensors of one, three and two legs are
forced (`kitForced_inclusion_letter`, `kitForced_eq`): the hypotheses on the forced coupons of the refinement of the
sites by readers on the added legs.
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

/-- **The inclusion of a bank wire read forwards is forced** at the kit. -/
theorem kitForced_inclusion_letter (m : Letter)
    (k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons) (hm : m.2 = false)
    (h : (plusCatalogue X B V).inclusion ((plusCatalogue X B V).side m) m = some k) : kitForced X B V k = true := by
  obtain ⟨b, mb⟩ := m
  simp only at hm
  subst hm
  exact kitForced_inclusion X B V _ b h

/-- **The equality tensors of one, three and two legs are forced** at the kit. -/
theorem kitForced_eq (s : Bool) (k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons)
    (h : (plusCatalogue X B V).eqOne s = some k ∨ (plusCatalogue X B V).eqDup s = some k ∨
      (plusCatalogue X B V).eqTwo s = some k) : kitForced X B V k = true := by
  rcases h with h | h | h
  · exact kitForced_eqOne X B V s h
  · exact kitForced_eqDup X B V s h
  · exact kitForced_eqTwo X B V s h

end SymPlGH.Paper.Section14Record
