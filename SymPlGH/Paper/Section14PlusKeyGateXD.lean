module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateDualEval
public import SymPlGH.Paper.Section14PlusKeyGateSnakeRoute
public import SymPlGH.Paper.Section14PlusWrapCrossNilChi
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-!
# The dual colour passing a word in the crossing of a wrap

Both snake identities hold at the two values selected by the colour cup and cap.
They give the empty word and the splitting of the word for the dual colour.
-/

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐂𝐝" s:max => colourAt X (routeTyping X) s true

private theorem xd_evalL {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (f : ℕ → ℕ)
    {G : GateValue (𝐂)} (h : plusEvalL X e f = some G) :
    ∃ (ℓ : Expr.Labels 𝐏 (𝐫𝐝) e) (ho : LabOne e ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v),
      G = eval (𝐂) e ℓ ho hp := by
  unfold plusEvalL at h
  split at h
  · rename_i hz
    exact ⟨hz.1.choose, hz.1.choose_spec.1, hz.2, (Option.some.inj h).symm⟩
  · contradiction

set_option maxHeartbeats 1600000 in
/-- The two snakes at the actual colour gates of a crossing. -/
theorem plusCrossA_snakes (s : Bool) {η ε : GateValue (𝐂)}
    (hη : plusCrossCupA X s = some η) (hε : plusCrossCapA X s = some ε) :
    η.src = [] ∧ η.tgt = [𝐥𝐨 (𝐂𝐨 s), 𝐥𝐨 (𝐂𝐝 s)] ∧
    ε.src = [𝐥𝐨 (𝐂𝐝 s), 𝐥𝐨 (𝐂𝐨 s)] ∧ ε.tgt = [] ∧
    (η ⊠ₗ ids (𝐂) [𝐥𝐨 (𝐂𝐨 s)] ≫ₗ ids (𝐂) [𝐥𝐨 (𝐂𝐨 s)] ⊠ₗ ε) = ids (𝐂) [𝐥𝐨 (𝐂𝐨 s)] ∧
    (ids (𝐂) [𝐥𝐨 (𝐂𝐝 s)] ⊠ₗ η ≫ₗ ε ⊠ₗ ids (𝐂) [𝐥𝐨 (𝐂𝐝 s)]) = ids (𝐂) [𝐥𝐨 (𝐂𝐝 s)] := by
  unfold plusCrossCupA at hη
  unfold plusCrossCapA at hε
  obtain ⟨ℓη, hη', pη, rfl⟩ := xd_evalL X _ _ hη
  obtain ⟨ℓε, hε', pε, rfl⟩ := xd_evalL X _ _ hε
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact eval_snake_route_kind (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (plusTD X (routeTyping X) (concExtra X)) (routePerm X)
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusKeyGD X) rfl
    (plusRD_laws X (routeTyping X) (concExtra X))
    (plusCore_rangeSection X (routeTyping X) (concExtra X))
    (plusTD_rangeSection X (routeTyping X) (concExtra X))
    (𝐂𝐨 s) (plusColP X) (colF_colourAt (X := X) s false) (colF_colourAt (X := X) s true)
    ℓη ℓε hη' hε' pη pε

/-- A dual crossing moves the dual colour between the two ends of the word. -/
theorem plusCrossXDW_moves_of_EW (s : Bool) (Y : Word)
    (hm : ∀ {E}, plusCrossEW X s Y = some E →
      E.src = Y.map (𝐥𝐨) ++ [𝐥𝐨 (𝐂𝐨 s)] ∧ E.tgt = [𝐥𝐨 (𝐂𝐨 s)] ++ Y.map (𝐥𝐨))
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s Y = some χ) :
    χ.Moves (bandLeftW (𝐥𝐨) Y) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] := by
  simp only [plusCrossXDW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨η, hη, E, he, ε, hε, rfl⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := plusCrossA_snakes X s hη hε
  exact dualCross_moves _ _ _ [𝐥𝐨 (𝐂𝐨 s)] [𝐥𝐨 (𝐂𝐨 s)] η E ε h₁ h₂ (hm he).1 (hm he).2 h₃ h₄

/-- The snake on the dual colour gives its crossing at the empty word. -/
theorem plusCrossXDW_nil_of_EW (s : Bool)
    (hn : plusCrossEW X s [] = some (ids (𝐂) [𝐥𝐨 (𝐂𝐨 s)]))
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s [] = some χ) :
    χ = ids (𝐂) [𝐥𝐨 (𝐂𝐝 s)] := by
  simp only [plusCrossXDW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨η, hη, E, he, ε, hε, rfl⟩ := h
  obtain ⟨-, -, h₃, -, -, hs⟩ := plusCrossA_snakes X s hη hε
  rw [Option.some.inj (he.symm.trans hn)]
  exact dualCross_nil (𝐂) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐨 s)] η ε h₃ hs

/-- Splitting a dual crossing uses the snake on the original colour. -/
theorem plusCrossXDW_append_of_EW (s : Bool) (A B : Word)
    (hm : ∀ Y {E}, plusCrossEW X s Y = some E →
      E.src = Y.map (𝐥𝐨) ++ [𝐥𝐨 (𝐂𝐨 s)] ∧ E.tgt = [𝐥𝐨 (𝐂𝐨 s)] ++ Y.map (𝐥𝐨))
    (ha : ∀ {E}, plusCrossEW X s (A ++ B) = some E →
      ∃ F G, plusCrossEW X s A = some F ∧ plusCrossEW X s B = some G ∧
        E = (ids (𝐂) (A.map (𝐥𝐨)) ⊠ₗ G ≫ₗ F ⊠ₗ ids (𝐂) (B.map (𝐥𝐨))))
    {χ : GateValue (𝐂)} (h : plusCrossXDW X s (A ++ B) = some χ) :
    ∃ f g, plusCrossXDW X s A = some f ∧ plusCrossXDW X s B = some g ∧
      f.Moves (bandLeftW (𝐥𝐨) A) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] ∧
      χ = rightSteps f g (bandLeftW (𝐥𝐨) A) (bandLeftW (𝐥𝐨) B) := by
  simp only [plusCrossXDW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨η, hη, E, he, ε, hε, rfl⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, hs, -⟩ := plusCrossA_snakes X s hη hε
  obtain ⟨F, G, hF, hG, rfl⟩ := ha he
  let f := dualCross (A.map (𝐥𝐨)) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] η F ε
  let g := dualCross (B.map (𝐥𝐨)) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] η G ε
  have hf : plusCrossXDW X s A = some f := by
    simp only [plusCrossXDW, hη, hF, hε, Option.bind_some, Option.map_some, f]
  have hg : plusCrossXDW X s B = some g := by
    simp only [plusCrossXDW, hη, hG, hε, Option.bind_some, Option.map_some, g]
  refine ⟨f, g, hf, hg, plusCrossXDW_moves_of_EW X s A (hm A) hf, ?_⟩
  rw [List.map_append]
  exact dualCross_append (A.map (𝐥𝐨)) (B.map (𝐥𝐨)) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)]
    [𝐥𝐨 (𝐂𝐨 s)] [𝐥𝐨 (𝐂𝐨 s)] [𝐥𝐨 (𝐂𝐨 s)] η F G ε η ε h₁ h₂
    (hm A hF).1 (hm A hF).2 (hm B hG).1 (hm B hG).2 h₃ h₄ h₁ h₂ h₃ h₄ hs


end SymPlGH.Paper.Section14Record
