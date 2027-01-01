module

public import SymPlGH.Paper.Section14PlusKeyGateXD
public import SymPlGH.Paper.Section14PlusKeyGatePassWord
public import SymPlGH.Paper.Section14PlusKeyGateEW

/-! # The dual crossing splits on old words -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.StepsDiscs.GateValue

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

local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐂" => plusKeyGD X
local notation "𝐂𝐝" s:max => colourAt X (routeTyping X) s true

theorem plusCrossXDW_moves (s : Bool) (Y : Word)
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s Y = some χ) :
    χ.Moves (bandLeftW (𝐥𝐨) Y) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] :=
  plusCrossXDW_moves_of_EW X s Y (plusCrossEW_moves X s Y) h

theorem plusCrossXDW_nil (s : Bool) {χ : GateValue (𝐂)} (h : plusCrossXDW X s [] = some χ) :
    χ = ids (𝐂) [𝐥𝐨 (𝐂𝐝 s)] :=
  plusCrossXDW_nil_of_EW X s (plusCrossEW_nil X s) h

/-- The outer dual colour crosses the first part of the word first. -/
theorem plusCrossXDW_append (s : Bool) (A B : Word)
    (hold : ∀ a ∈ A ++ B, a.1 ∈ (concreteCat X).oldNames)
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s (A ++ B) = some χ) :
    ∃ f g, plusCrossXDW X s A = some f ∧ plusCrossXDW X s B = some g ∧
      f.Moves (bandLeftW (𝐥𝐨) A) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] ∧
      χ = rightSteps f g (bandLeftW (𝐥𝐨) A) (bandLeftW (𝐥𝐨) B) :=
  plusCrossXDW_append_of_EW X s A B (plusCrossEW_moves X s) (plusCrossEW_append X s A B hold) h

theorem plusCrossXDW_cons (s : Bool) (x : Letter) (xs : Word)
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames)
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s (x :: xs) = some χ) :
    ∃ f g, plusCrossXDW X s [x] = some f ∧ plusCrossXDW X s xs = some g ∧
      f.Moves [𝐥𝐨 x] [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] ∧
      χ = rightSteps f g [𝐥𝐨 x] (bandLeftW (𝐥𝐨) xs) :=
  plusCrossXDW_append X s [x] xs hold h

/-- The dual-colour part of the letter-by-letter passage of a port. -/
theorem plusCrossXDW_wordPass (s : Bool) :
    WordPass (𝐥𝐨) (fun a => a.1 ∈ (concreteCat X).oldNames) [𝐥𝐨 (𝐂𝐝 s)]
      (fun Y _ => plusCrossXDW X s Y) :=
  WordPass.of_split (fun _ => plusCrossXDW_nil X s)
    (fun x xs _ hold => plusCrossXDW_cons X s x xs hold)


end SymPlGH.Paper.Section14Record
