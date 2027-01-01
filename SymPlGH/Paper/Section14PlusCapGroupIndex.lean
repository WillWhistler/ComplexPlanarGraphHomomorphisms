module

public import SymPlGH.Paper.Section14PlusCapIndex
public import SymPlGH.Paper.Section14PlusC1CapLetters
public import SymPlGH.Paper.Section14PlusC3RotNames

/-! # Turn indices of a pairing with one cap for each rotated letter -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

theorem c1Cap_slot_path {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (Y : Word) (j : ℕ), capSlotPath (Section14Composite.leafPorts Cat ws Y) j = rotCapPath Y j
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: y :: Y, j+1 => congrArg (Step.compR :: ·) (c1Cap_slot_path Cat ws (y::Y) j)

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0

set_option maxHeartbeats 3000000

local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐪𝐬" => Section14Composite.leafPorts 𝐂 wsr Y
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

variable {wsr : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (𝐗) (𝐂.plusProgram wsr) c = some (⟨[], [], E⟩, ps))
  {p : List Step} {Y : Word} (hY : 𝐂.Listed Y)
  (hp : compressedSub c p = some (𝐂.capPorts wsr 𝐪𝐬)) {j : ℕ} (hj : j < Y.length)

include hE hY hp hj in
/-- The two actual reader positions of the image of a rotated letter. -/
theorem c1Cap_group_turn_coord :
    let ws := 𝐂.plusProgram wsr
    let path := p ++ rotCapPath Y j
    let m := compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c path
    let y := (compressedBase c p 0 + capSlotBase 𝐂 wsr 𝐪𝐬 j, 0)
    (𝐰𝐜)[m]? = some (offAt E path + 3) ∧
      (𝐰𝐜)[m+1]? = some (offAt E path + 6) ∧ (y,m) ∈ (𝐓𝐬) ∧ (y,m+1) ∈ (𝐓𝐬) := by
  have hcap := (compressedSub_append _ hp).trans (capPorts_rotCapPath X wsr Y j hj)
  have hw := portWordAt_leaf 𝐂 wsr Y[j] (hY _ (List.getElem_mem _))
  have hh : 0 < (portWordAt (𝐂.plusProgram wsr) (𝐂.leafAddr wsr Y[j], false)).length := by rw [hw]; simp
  have hr := plusCap_turn_pair X (hE := hE) hcap hh
  have hb : compressedBase c (p ++ rotCapPath Y j) 0 =
      compressedBase c p 0 + capSlotBase 𝐂 wsr 𝐪𝐬 j := by
    rw [compressedBase_append_at _ hp, ← c1Cap_slot_path 𝐂 wsr Y j]
    exact (capPorts_slot 𝐂 wsr 𝐪𝐬 j _ (by simpa [Section14Composite.leafPorts] using hj)).2
  rw [hb, hw] at hr
  simpa only [List.length_singleton, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using hr

include hE hY hp hj in
/-- Either occurrence of the letter in the coordinates of the rotated front
has a turn index on the same cap leaf. -/
theorem c1Cap_group_turn_rotCoords {o i : ℕ}
    (hoff : offAt E (p ++ rotCapPath Y j) = o + offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Y) (rotCapPath Y j))
    (hi : i = Y.length - 1 - j ∨ i = Y.length + j) :
    let y := (compressedBase c p 0 + capSlotBase 𝐂 wsr 𝐪𝐬 j, 0)
    ∃ m, (wordCoords (𝐂.plusProgram wsr) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐂.plusProgram wsr)) c)[m]? =
        some (((rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Y).map (· + o)).getD i 0) ∧
      (y,m) ∈ turnLetters (𝐗) (𝐂.plusProgram wsr) (𝐜𝐮) plusTabTurns c 0 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c1Cap_group_turn_coord X hE hY hp hj
  obtain ⟨hr₁,hr₂⟩ := rotCoords_legs (𝐔) 𝐥𝐨 (𝐡𝐝) Y j hj
  rcases hi with rfl|rfl
  · refine ⟨_, ?_, h₃⟩
    rw [h₁, hoff, List.getD_eq_getElem?_getD, List.getElem?_map, hr₁, Option.map_some, Option.getD_some]
    exact congrArg some ((Nat.add_assoc _ _ _).trans (Nat.add_comm _ _))
  · refine ⟨_, ?_, h₄⟩
    rw [h₂, hoff, List.getD_eq_getElem?_getD, List.getElem?_map, hr₂, Option.map_some, Option.getD_some]
    exact congrArg some ((Nat.add_assoc _ _ _).trans (Nat.add_comm _ _))


end SymPlGH.Paper.Section14Record
