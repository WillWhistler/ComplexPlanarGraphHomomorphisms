module

public import SymPlGH.Paper.Section14PlusKeyGateEWMap
public import SymPlGH.Paper.Section14PlusKeyGateMapCup
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs

/-! # The mirrored read cup of a word at the lifted gates -/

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

local notation "𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

private theorem rc_nReads {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), nReads e = (readLettersOf e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp a b => by simp only [nReads, readLettersOf, List.length_append, rc_nReads a, rc_nReads b]
  | _, _, .tensor a b => by simp only [nReads, readLettersOf, List.length_append, rc_nReads a, rc_nReads b]

/-- At the cup of an old word every letter of the reader layer is retained. -/
theorem plusMirDrop_readCup (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    plusMirDrop X (readCup (𝐥𝐨) (plusLCup X) Y) =
      readCup (𝐥𝐨) (fun a => (𝐔).toMirrors (plusLCup X a)) Y := by
  have hh : ∀ a ∈ Y, plusColP X (𝐥𝐨 a) = false ∧ plusColP X (𝐥𝐨 (dualLetter a)) = false := by
    intro a ha
    have h₁ : a ∈ (concreteCat X).letters := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    have h₂ : dualLetter a ∈ (concreteCat X).letters :=
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    exact ⟨plus_colF_old X h₁ (hold a ha), plus_colF_old X h₂ (hold a ha)⟩
  exact mapSig_readDropK_readCup (R := 𝐔) (U := (𝐔).withMirrors.signature) (plusColP X) (𝐥𝐨) (𝐝)
    (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx Y hh

/-- A single mirrored cup has no readers. -/
theorem plusLCupM_nReads (a : Letter) : nReads ((𝐔).toMirrors (plusLCup X a)) = 0 := by
  erw [rc_nReads, RecordDatum.toMirrors, ew_readLetters_map]
  exact congrArg List.length (readLettersOf_letterCupOf (R' := 𝐔) (𝐥𝐨) (𝐝) a)

/-- The reader order is the word followed by its dual. -/
theorem plusRCWord_reads (Y : Word) :
    readLettersOf (readCup (𝐥𝐨) (fun a => (𝐔).toMirrors (plusLCup X a)) Y) =
      (Y ++ WordNode.dualWord Y).map (𝐥𝐨) := by
  unfold RecordDatum.toMirrors
  erw [← mapSig_readCup, ew_readLetters_map]
  exact readLettersOf_readCup (R' := 𝐔) (𝐥𝐨) (𝐝) Y

theorem plusRCWord_perm (Y : Word) :
    wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ ((Y ++ WordNode.dualWord Y).map (𝐥𝐨)) :=
  wordPerm_eq_of_untwisted _ (plusCupU X (routeTyping X) (concExtra X) Y)


end SymPlGH.Paper.Section14Record
