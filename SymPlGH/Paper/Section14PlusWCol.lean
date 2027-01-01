module

public import SymPlGH.Paper.Section14PlusCrossWrapChiGate
public import SymPlGH.Paper.Section14PlusDetachedEqDup

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐜" => concreteCat X
local notation "𝐑" => routeTyping X
local notation "𝐞" => concExtra X

set_option maxHeartbeats 2000000 in
/-- Both colours have crossing entries on the string of old letters and its dual. -/
theorem wb_hcol (x : Letter) (X' : List Letter)
    (hold : ∀ y ∈ x :: X', y.1 ∈ (concreteCat X).oldNames) :
    ∀ s : Bool, (𝐜).colourLetter s false = colourAt X 𝐑 s false ∧
      colF (𝐜) (plusLo X 𝐑 𝐞 ((𝐜).colourLetter s false)) = true ∧
      colF (𝐜) (plusLo X 𝐑 𝐞 ((𝐜).colourLetter s true)) = true ∧
      (∃ E₁ : OExpr (plusRD X 𝐑 𝐞).signature
          ((WordNode.dualWord (x :: X') ++ [(𝐜).colourLetter s false]).map (plusLo X 𝐑 𝐞))
          (((𝐜).colourLetter s false :: WordNode.dualWord (x :: X')).map (plusLo X 𝐑 𝐞)),
        (plusX X 𝐑 𝐞).table (𝐜).crossLabel (WordNode.dualWord (x :: X') ++ [(𝐜).colourLetter s false])
          ((𝐜).colourLetter s false :: WordNode.dualWord (x :: X')) = some E₁) ∧
      (∃ E₂ : OExpr (plusRD X 𝐑 𝐞).signature (((x :: X') ++ [(𝐜).colourLetter s false]).map (plusLo X 𝐑 𝐞))
          (((𝐜).colourLetter s false :: (x :: X')).map (plusLo X 𝐑 𝐞)),
        (plusX X 𝐑 𝐞).table (𝐜).crossLabel ((x :: X') ++ [(𝐜).colourLetter s false])
          ((𝐜).colourLetter s false :: (x :: X')) = some E₂) := by
  intro s
  refine ⟨rfl, colF_colourLetter (Cat := concreteCat X) s false,
    colF_colourLetter (Cat := concreteCat X) s true, ?_, ?_⟩
  · apply Option.isSome_iff_exists.mp
    apply plusX_cross_some X 𝐑 𝐞 s (WordNode.dualWord (x :: X'))
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact hold z (List.mem_reverse.mp hz)
  · exact Option.isSome_iff_exists.mp (plusX_cross_some X 𝐑 𝐞 s (x :: X') hold)


end SymPlGH.Paper.Section14Record
