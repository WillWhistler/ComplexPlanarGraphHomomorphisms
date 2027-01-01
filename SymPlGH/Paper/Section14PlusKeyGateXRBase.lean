module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap

/-! # Splitting the read cup and read cap at the first letter -/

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

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐂" => plusKeyGD X
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐚" s:max => 𝐥𝐨 (colourAt X (routeTyping X) s false)

/-- The first cup and cap sit outside and inside the other turns, respectively.
The shifted reader function starts at the second letter. -/
structure PlusCrossReadSplit : Prop where
  cup : ∀ (x : Letter) (xs : Word) (ns : ℕ → ℕ),
    (∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames) →
    ∀ {rc}, plusCrossRCW X (x :: xs) ns = some rc →
    ∃ f g, plusCrossRCW X [x] (fun _ => ns 0) = some f ∧
      plusCrossRCW X xs (fun i => ns (i+1)) = some g ∧
      rc = f ≫ₗ ids (𝐂) [𝐥𝐨 x] ⊠ₗ g ⊠ₗ ids (𝐂) [𝐥𝐨 (dualLetter x)]
  cap : ∀ (x : Letter) (xs : Word) (ns : ℕ → ℕ),
    (∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames) →
    ∀ {rk}, plusCrossRKW X (x :: xs) ns = some rk →
    ∃ f g, plusCrossRKW X [x] (fun _ => ns 0) = some f ∧
      plusCrossRKW X xs (fun i => ns (i+1)) = some g ∧
      rk = ids (𝐂) ((WordNode.dualWord xs).map (𝐥𝐨)) ⊠ₗ f ⊠ₗ ids (𝐂) (xs.map (𝐥𝐨)) ≫ₗ g

end SymPlGH.Paper.Section14Record
