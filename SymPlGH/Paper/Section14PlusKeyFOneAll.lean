module

public import SymPlGH.Paper.Section14PlusKeyFOneDetAt
public import SymPlGH.Paper.Section14PlusKeyFOneRotAt
public import SymPlGH.Paper.Section14PlusWrapCrossNilChi

/-! # Values of the pieces of a crossing at the induced labels -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Plus

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs.GateValue
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {wsr : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X
local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐂" => plusKeyGD X
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐀" => (concreteCat X).colourLetter
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐌" => Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx




local notation "𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)

set_option maxHeartbeats 1000000 in
/-- F1 for every crossing with a nonempty port. The double identity
    rotation belongs to the band case. -/
theorem plusCrossChiW_eval_of_shape (X : RouteEntrance D DL DR C)
    {p Z : Word} {χ : Term Letter (Section14Composite.Piece (𝐃))}
    (hsh : PlusCrossChiShape (concreteCat X) wsr p χ Z)
    (hne : p ≠ []) (hq : CrossChiPortsBelow (X := X) (wsr := wsr) χ)
    (hold : ∀ a ∈ Z, a.1 ∈ (concreteCat X).oldNames)
    {u v : List (Fin (𝐔).letters)} {chiE : OExpr (𝐔).signature u v} {pχ : List ℕ}
    (hχ : CExpr.expandVars (𝐗) (𝐖) (flatten (concreteCat X) wsr χ) = some (⟨u, v, chiE⟩, pχ))
    (Q : ℕ → Bool) (hk : KindDrops Q (𝐏𝐜) chiE) (ns : ℕ → ℕ)
    (μ : Expr.Labels (𝐏) (𝐫𝐝) ((𝐔).toMirrors (dropReads Q chiE))) (hμ : LabOne _ μ)
    (hr : CrossLayerReads Z.length ns _ μ) (hP : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    plusCrossChiW X (plusCrossShpOf X p) Z ns = some (eval (𝐂) _ μ hμ hP) := by
  have hZo : ∀ a ∈ Z, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := hold
  have hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false := by
    intro a ha
    have hm : a ∈ (concreteCat X).letters := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    have hd : dualLetter a ∈ (concreteCat X).letters :=
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    exact ⟨plus_colF_old X hm (hold a ha), plus_colF_old X hd (hold a ha)⟩
  rcases hsh with ⟨s,a,hp,hc,hw⟩ | ⟨oR,oL,a,hp,hc,hw⟩
  · have hb := hq a (Or.inl ⟨s,hc⟩)
    rw [pws_single] at hw
    rw [hc] at hχ
    rw [hp, plusCrossShpOf_det]
    exact plusCrossChiW_det_fast (X := X) s hb hw hZ hZo hχ Q hk ns μ hμ hr hP
  · rw [hp] at hne ⊢
    have hside : oR ≠ none ∨ oL ≠ none := by
      by_cases hR : oR = none
      · right
        intro hL
        rw [hR, hL] at hne
        exact hne rfl
      · exact Or.inl hR
    have hb := hq a (Or.inr ⟨oR,oL,hc,hside⟩)
    rw [pws_single] at hw
    rw [hc] at hχ
    exact plusCrossChiW_rot_eval (X := X) (wsr := wsr) oR oL hne hb hw hZ hZo hχ Q hk ns μ hμ hr hP

end Plus
end SymPlGH.Paper.Section14Record
