module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14RecordPlusEntryInclusionKit
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable

/-! # Table and permutation of the right crossing on an old word -/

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

local notation "𝐑" => routeTyping X
local notation "𝐞" => concExtra X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞)
local notation "𝐀" s:arg => colourAt X 𝐑 s false

/-- On old words the crossing table chooses the side specified by the input colour. -/
theorem plusCrossEW_crossTable (s : Bool) (Y : Word) (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) :
    crossTable X 𝐑 𝐞 (Y ++ [𝐀 s]) (𝐀 s :: Y) = crossReadR X 𝐑 𝐞 s Y := by
  have hY : ∀ y ∈ Y, y.1 ∈ (routeTable X 𝐑).oldLetters := hold
  have hS : (crossTableS X 𝐑 𝐞 s (Y ++ [𝐀 s]) (𝐀 s :: Y)).isSome := by
    unfold crossTableS
    rw [dite_eq_left (by simpa using hY), Option.isSome_map, List.dropLast_concat]
    exact crossReadR_isSome X 𝐑 𝐞 s Y (fun y hy => routeNames_old X 𝐑 _ (hY y hy))
  have hT : (crossTable X 𝐑 𝐞 (Y ++ [𝐀 s]) (𝐀 s :: Y)).isSome := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hS
    unfold crossTable
    cases s
    · rw [he]; rfl
    · rw [he]
      cases crossTableS X 𝐑 𝐞 false (Y ++ [𝐀 true]) (𝐀 true :: Y) <;> rfl
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp hT
  obtain ⟨s',Y',-,hv,-,e',he',heq⟩ := crossTable_shape X 𝐑 𝐞 he
  obtain ⟨hs,hw⟩ := List.cons.inj hv
  have hs' := colourAt_inj X hs
  subst s' Y'
  rw [he, he', eq_of_heq heq]

theorem plusCrossEW_table (s : Bool) (Y : Word) (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames) :
    (plusX X 𝐑 𝐞).table (plusCrossLabel X 𝐑) (Y ++ [𝐀 s]) (𝐀 s :: Y) =
      crossReadR X 𝐑 𝐞 s Y := by
  change plusTableT X 𝐑 𝐞 (plusTrLabel X 𝐑) _ _ = _
  rw [plusTableT, ite_eq_left rfl, plusCrossEW_crossTable X s Y hold]
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp (crossReadR_isSome X 𝐑 𝐞 s Y
    (fun y hy => routeNames_old X 𝐑 _ (hold y hy)))
  rw [he]
  rfl

theorem plusCrossEW_untwisted (s : Bool) (Y : Word) (hold : ∀ y ∈ Y, y.1 ∈ (concreteCat X).oldNames)
    {e : OExpr (plusRD X 𝐑 𝐞).signature _ _} (he : crossWordR X 𝐑 𝐞 s false false Y = some e) :
    Expr.Untwisted (𝐓𝐋𝐔).σ e := by
  have hc := plusCrossEW_crossTable X s Y hold
  rw [crossReadR, he, Option.map_some] at hc
  exact (plusCrossTable_untwisted X 𝐑 𝐞 _ _ hc).1


end SymPlGH.Paper.Section14Record
