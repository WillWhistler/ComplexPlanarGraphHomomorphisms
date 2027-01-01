module

public import SymPlGH.Paper.Section14PlusKeyGateXRCore
public import SymPlGH.Paper.Section14PlusKeyGateEW

/-! # The colour passing an old word from the left -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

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

local notation "𝐂" => plusKeyGD X
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐚" s:max => 𝐥𝐨 (colourAt X (routeTyping X) s false)

theorem plusCrossXRW_nil (s : Bool) (ns : ℕ → ℕ) {χ}
    (h : plusCrossXRW X s [] ns = some χ) : χ = ids (𝐂) [𝐚 s] :=
  plusCrossXRW_nil_of_EW X s ns (plusCrossEW_nil X s) h

theorem plusCrossXRW_moves (s : Bool) (Y : Word) (ns : ℕ → ℕ) {χ}
    (h : plusCrossXRW X s Y ns = some χ) : χ.Moves (bandLeftW (𝐥𝐨) Y) [𝐚 s] [𝐚 s] :=
  plusCrossXRW_moves_of_EW X s Y ns (plusCrossEW_moves X s _) h

theorem plusCrossXRW_cons (hR : PlusCrossReadSplit X)
    (s : Bool) (x : Letter) (xs : Word) (ns : ℕ → ℕ)
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames)
    {χ} (h : plusCrossXRW X s (x :: xs) ns = some χ) :
    ∃ f g, plusCrossXRW X s [x] (fun _ => ns 0) = some f ∧
      plusCrossXRW X s xs (fun i => ns (i+1)) = some g ∧
      f.Moves [𝐥𝐨 x] [𝐚 s] [𝐚 s] ∧ χ = rightSteps f g [𝐥𝐨 x] (bandLeftW (𝐥𝐨) xs) :=
  plusCrossXRW_cons_of_EW X hR s x xs ns (plusCrossEW_moves X s)
    (plusCrossEW_dual_cons X s x xs hold) hold h


end SymPlGH.Paper.Section14Record
