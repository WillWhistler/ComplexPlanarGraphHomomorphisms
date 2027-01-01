module

public import SymPlGH.Paper.Section14RecordPlusEvalKit

/-!
# Facts of the evaluation of `D⁺` at the kit (Section 14.10; Lemma 14.37)

The evaluation expansion at the kit is the expansion of `D⁺` with the evaluation table (`kitEvalX_eq`). The evaluation
table agrees with the table of `D⁺` at the transport label (`kitEvalTable_tr`), the label of the transports and of the
crossings of the catalogue (`plusCatalogue_transLabel`). No label of an island core is the transport label
(`kitCloseLabel_ne`, `kitEvalData_labCu_ne` and the like). The outputs of every fixed tensor are letters of the
catalogue (`flatW_mem_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-- **The strings of the letters of a catalogue are letters of the catalogue.** -/
theorem flatW_mem_letters {P : PlusData} (Cat : PlusCatalogue P) (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  obtain ⟨b, -, hab⟩ := List.mem_flatMap.mp ha
  exact Cat.wl_listed b a hab

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)

/-- **The evaluation expansion at the kit is the expansion of `D⁺` with the evaluation table.** -/
theorem kitEvalX_eq : kitEvalX X B V = { (plusDataKit X B V).X with
    table := plusEvalTableT X (routeTyping X) (kitExtra X B V) (kitIslandTable X B V) } := rfl

/-- The label of the transports of the catalogue is the transport label of `D⁺`. -/
theorem plusCatalogue_transLabel : (plusCatalogue X B V).transLabel = plusTrLabel X (routeTyping X) := rfl

/-- **The evaluation table agrees with the table of `D⁺` at the transport label.** -/
theorem kitEvalTable_tr (l : ℕ) (hl : l = plusTrLabel X (routeTyping X)) :
    plusEvalTableT X (routeTyping X) (kitExtra X B V) (kitIslandTable X B V) l = (plusDataKit X B V).X.table l := by
  subst hl
  funext u v
  exact plusEvalTableT_tr X (routeTyping X) (kitExtra X B V) _ u v

/-- **No island label of the route is the transport label.** -/
theorem islandLabel_ne_trLabel (sh : IslandShape) : (𝕋).islandLabel sh ≠ plusTrLabel X (routeTyping X) :=
  ((𝕋).islandLabel_apart sh).2.2.2.2.1

theorem kitCloseLabel_ne (s : Bool) (b : ℕ) : kitCloseLabel X B V s b ≠ plusTrLabel X (routeTyping X) :=
  islandLabel_ne_trLabel X _

theorem coreLabel_ne (k : CoreKind) : coreLabel (𝕋) (𝕋).islandLabel k ≠ plusTrLabel X (routeTyping X) := by
  cases k <;> (unfold coreLabel; exact islandLabel_ne_trLabel X _)

/-- **No label of an island core of the kit is the transport label.** -/
theorem kitEvalData_labels_ne (s : Bool) (b : ℕ) :
    (kitEvalData X B V).labCl s b ≠ plusTrLabel X (routeTyping X) ∧
      (kitEvalData X B V).labCu s ≠ plusTrLabel X (routeTyping X) ∧
      (kitEvalData X B V).labDp s ≠ plusTrLabel X (routeTyping X) ∧
      (kitEvalData X B V).labSl s ≠ plusTrLabel X (routeTyping X) ∧
      (kitEvalData X B V).labDl s ≠ plusTrLabel X (routeTyping X) :=
  ⟨kitCloseLabel_ne X B V s b, coreLabel_ne X (.cu s), coreLabel_ne X (.dp s), coreLabel_ne X (.sl s),
    coreLabel_ne X (.dl s)⟩

end SymPlGH.Paper.Section14Record
