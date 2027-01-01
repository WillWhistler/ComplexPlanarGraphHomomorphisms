module

public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkTransLine

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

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

local notation "𝐑" => routeTyping X
local notation "𝐞" => concExtra X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞)
local notation "𝐌" => plusML X 𝐑 𝐞
local notation "𝐥𝐨" => plusLo X 𝐑 𝐞

set_option maxHeartbeats 2000000 in
/-- The old letters and their duals are lines at every lift and keep their readers. -/
theorem wb_hlines (x : Letter) (X' : List Letter)
    (hold : ∀ y ∈ x :: X', y.1 ∈ (concreteCat X).oldNames) :
    (∀ y ∈ x :: X', ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 y))) ∧
    (∀ y ∈ x :: X', ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter y)))) ∧
    (∀ a ∈ ((x :: X') ++ WordNode.dualWord (x :: X')).map (𝐥𝐨), colF (concreteCat X) a = false) := by
  refine ⟨fun y hy => plusML_isLine_old X 𝐑 𝐞 y (hold y hy),
    fun y hy => plusML_isLine_old X 𝐑 𝐞 (dualLetter y) (hold y hy), ?_⟩
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  have ho : y.1 ∈ (concreteCat X).oldNames := by
    rcases List.mem_append.mp hy with h | h
    · exact hold y h
    · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact hold b hb
  exact plus_colF_old X (mem_nameLetters.mpr (routeNames_old X 𝐑 _ ho)) ho


end SymPlGH.Paper.Section14Record
