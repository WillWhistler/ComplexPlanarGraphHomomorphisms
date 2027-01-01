module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Even.Direct.Degree.DegreeTwoHistoryA

/-!
# The spelled letters of the catalogue at the kit are no colour letters

At the catalogue of the expansion of the closed diagram (Section 14.10), every letter of a spelled wire type is an old
letter of the table, while the two colour letters are the strands of the sides, which are not old. So no spelled
letter is a colour letter (`plusCatalogue_wl_not_colour`), in particular at the blocks and banks of the route
(`plusCatalogue_route_wl_not_colour`).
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

/-- **No spelled letter of the catalogue at the kit is a colour letter.** -/
theorem plusCatalogue_wl_not_colour (B : KitBlocks X) (V : KitBanks B) :
    ∀ x, ∀ a ∈ (plusCatalogue X B V).wl x, (plusCatalogue X B V).isColour a = false := by
  intro x a ha
  have hold : a.1 ∈ (routeTable X (routeTyping X)).oldLetters := flatLetter_old X B x a ha
  have hs : ∀ s : Bool, a.1 ≠ ((plusCatalogue X B V).colour s).1 := fun s h => by
    have hc : ((plusCatalogue X B V).colour s).1 = (routeTable X (routeTyping X)).L.strand s := rfl
    exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) s (hc ▸ h ▸ hold)
  simp only [PlusCatalogue.isColour, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨hs false, hs true⟩

/-- **No spelled letter of the catalogue at the blocks and banks of the route is a colour letter.** -/
theorem plusCatalogue_route_wl_not_colour :
    ∀ x, ∀ a ∈ (plusCatalogue X (routeBlocks X) (routeBanks X)).wl x,
      (plusCatalogue X (routeBlocks X) (routeBanks X)).isColour a = false :=
  plusCatalogue_wl_not_colour X (routeBlocks X) (routeBanks X)

end SymPlGH.Paper.Section14Record
