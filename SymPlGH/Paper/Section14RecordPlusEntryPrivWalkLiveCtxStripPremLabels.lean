module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripWordsRecord

/-!
# The strip labels among the labels of the island cores at the kit (Section 14.10)

Of the labels of the evaluation data at the kit, only the strip labels are strips of the evaluation expression
(`kitStripL_labels`): the label of a kind of island core is a strip label exactly at a strip, the labels being
distinct for distinct kinds, and the label of the closure of the chart of any wire is the label of a closure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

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

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V

/-- **The label of a kind of island core is a strip label only at a strip**, the labels of distinct kinds being
distinct. -/
theorem coreStripL_coreLabel_any (k : CoreKind) (hk : ∀ s, k ≠ .sl s) :
    coreStripL 𝐤 (coreLabel 𝕋 (𝕋).islandLabel k) = false := by
  unfold coreStripL
  rcases h : (𝐤) (coreLabel 𝕋 (𝕋).islandLabel k) with _ | k'
  · rfl
  · cases k' with
    | sl s =>
        exact absurd (routeCoreLabel_injective X (routeCoreOf_label h)) (hk s)
    | _ => rfl

/-- **The strip labels among the labels of the evaluation data at the kit**: the strip label of either side is a
strip of the evaluation expression, the labels of the units, the splits, the leaves and the closures are not. -/
theorem kitStripL_labels :
    (∀ s, kitStripL X B V (𝐄.labSl s) = true) ∧ (∀ s, kitStripL X B V (𝐄.labDp s) = false) ∧
      (∀ s, kitStripL X B V (𝐄.labDl s) = false) ∧ (∀ s b, kitStripL X B V (𝐄.labCl s b) = false) ∧
      ∀ s, kitStripL X B V (𝐄.labCu s) = false := by
  have hoff : ∀ (k : CoreKind), (∀ s, k ≠ .sl s) → kitStripL X B V (coreLabel 𝕋 (𝕋).islandLabel k) = false :=
    fun k hk => by
      show (coreLabel 𝕋 (𝕋).islandLabel k != (plusCatalogue X B V).transLabel &&
        coreStripL 𝐤 (coreLabel 𝕋 (𝕋).islandLabel k)) = false
      rw [coreStripL_coreLabel_any X k hk, Bool.and_false]
  refine ⟨fun s => ?_, fun s => hoff (.dp s) (fun _ h => by cases h), fun s => hoff (.dl s) (fun _ h => by cases h),
    fun s b => hoff (.cl s _) (fun _ h => by cases h), fun s => hoff (.cu s) (fun _ h => by cases h)⟩
  have hmem : CoreKind.sl s ∈ coreKinds 𝕋 := by unfold coreKinds; cases s <;> simp
  show (coreLabel 𝕋 (𝕋).islandLabel (.sl s) != (plusCatalogue X B V).transLabel &&
    coreStripL 𝐤 (coreLabel 𝕋 (𝕋).islandLabel (.sl s))) = true
  have hne : coreLabel 𝕋 (𝕋).islandLabel (.sl s) ≠ (plusCatalogue X B V).transLabel :=
    ne_plusTrLabel_of_coreOf X (routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) hmem)
  rw [coreStripL_coreLabel X hmem]
  simpa using hne

end Kit

end SymPlGH.Paper.Section14Record
