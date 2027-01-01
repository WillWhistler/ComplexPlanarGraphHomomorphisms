module
public import SymPlGH.Paper.Section14PlusKeyGateEWMap
public import SymPlGH.Paper.Section14PlusKeyEWFields
public import SymPlGH.Paper.Section14PlusWrapCrossNilChi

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
local notation "𝐥𝐨" => plusLo X 𝐑 𝐞
local notation "𝐔" => plusRD X 𝐑 𝐞
local notation "𝐆" => plusKeyGD X
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐈" => (𝐔).embedIdx
local notation "𝐄𝐖" => ewVal (𝐆) (𝐈) (𝐔).input_embedIdx (𝐔).output_embedIdx (plusNumJ X 0 0)
set_option maxHeartbeats 2000000

/-- The boundary words of a defined right crossing. -/
theorem plusCrossEW_moves (s : Bool) (Y : Word) {E : GateValue (𝐆)}
    (h : plusCrossEW X s Y = some E) :
    E.src = Y.map (𝐥𝐨) ++ [𝐥𝐨 (𝐀 s)] ∧ E.tgt = [𝐥𝐨 (𝐀 s)] ++ Y.map (𝐥𝐨) := by
  obtain ⟨e, -, he⟩ := Option.bind_eq_some_iff.mp h
  unfold plusEvalL at he
  split at he
  · obtain rfl := (Option.some.inj he).symm
    exact ⟨List.map_append, rfl⟩
  · cases he

/-- A reader-free expression uses the common gate value for every choice of the reader numbers. -/
theorem ew_plusEvalL {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (hr : readLettersOf e = []) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) (f : ℕ → ℕ) :
    plusEvalL X ((𝐔).toMirrors e) f = some ((𝐄𝐖) e hp) := by
  have hr' : readLettersOf ((𝐔).toMirrors e) = [] :=
    (ew_readLetters_map (𝐈) (𝐔).input_embedIdx (𝐔).output_embedIdx e).trans hr
  have hL : LayerReads f ((𝐔).toMirrors e) (labF (𝐆) (plusNumJ X 0) _) := by
    intro m t ht
    rw [ew_readSlots_nil _ hr', List.getElem?_nil] at ht
    cases ht
  unfold plusEvalL
  rw [dite_eq_left ⟨⟨_, labOne_labF (𝐆) _ _, hL⟩,hp⟩]
  exact congrArg some (eval_noReads (𝐆) _ hr' _ _ _ _ _ _)

/-- On an old word only the crossing remains after replacing its colour reader. -/
theorem plusCrossEW_eval (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    {e : OExpr (𝐔).signature _ _} (he : crossWordR X 𝐑 𝐞 s false false Y = some e) :
    plusCrossEW X s Y = some ((𝐄𝐖) e (wordPerm_eq_of_untwisted e (plusCrossEW_untwisted X s Y hold he))) := by
  have hp := wordPerm_eq_of_untwisted e (plusCrossEW_untwisted X s Y hold he)
  obtain ⟨e',he'⟩ := Option.isSome_iff_exists.mp
    (crossReadR_isSome X 𝐑 𝐞 s Y (fun a ha => routeNames_old X 𝐑 _ (hold a ha)))
  obtain ⟨h₁,h₂⟩ := readDropK_crossReadR X 𝐑 𝐞 (plusColP X) s Y (colF_colourAt (X := X) s false) he he'
  rw [h₂] at h₁
  have hr := readLettersOf_crossWordR X 𝐑 𝐞 s false false Y he
  unfold plusCrossEW
  erw [plusCrossEW_table X s Y hold, he', Option.bind_some]
  unfold plusMirDrop
  erw [h₁, ew_plusEvalL X _ (by simp only [readLettersOf, hr, List.append_nil]) hp,
    ewVal_comp _ _ _ _ _ _ _ hp rfl, ewVal_tensor _ _ _ _ _ _ _ rfl rfl,
    ewVal_comp _ _ _ _ _ _ _ rfl rfl, ewVal_id, ewVal_id, comp_ids, ids_tensor_ids]
  exact congrArg some (comp_ids_of _ rfl)

/-- The colour crossing the empty word is unchanged. -/
theorem plusCrossEW_nil (s : Bool) : plusCrossEW X s [] = some (ids (𝐆) [𝐥𝐨 (𝐀 s)]) := by
  have h : crossWordR X 𝐑 𝐞 s false false [] = some
      (castSource (by simp) (Expr.id [𝐥𝐨 (𝐀 s)])) := rfl
  rw [plusCrossEW_eval X s [] (by simp) h]
  rfl

end SymPlGH.Paper.Section14Record
