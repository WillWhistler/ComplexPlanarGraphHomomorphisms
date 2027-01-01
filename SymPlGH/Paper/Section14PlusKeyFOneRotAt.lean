module

public import SymPlGH.Paper.Section14PlusKeyFOneRotPrep

/-! # The crossings of a rotation at the labels of a key -/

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


local notation "𝐁" => plusDataAt X (routeTyping X) (concExtra X)
local notation "𝐰" o:max => (rotSideColours (concreteCat X) o).map (𝐥𝐨)


set_option maxHeartbeats 1500000 in
/-- At a nonempty port pass through each active side in turn. -/
theorem plusCrossChiW_rot_eval (oR oL : Option (RotSide (𝐁)))
    (hne : rotSideColours (concreteCat X) oR ++ rotSideColours (concreteCat X) oL ≠ [])
    {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr) {Z : Word}
    (hpw : portWordAt (𝐖) p = Z)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (hZo : ∀ a ∈ Z, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {u v : List (Fin (𝐔).letters)} {chiE : OExpr (𝐔).signature u v} {pχ : List ℕ}
    (hχ : CExpr.expandVars (𝐗) (𝐖) (flatten (concreteCat X) wsr (rotChi (concreteCat X) wsr oR oL p)) =
      some (⟨u, v, chiE⟩, pχ))
    (Q : ℕ → Bool) (hk : KindDrops Q (𝐏𝐜) chiE) (ns : ℕ → ℕ)
    (μ : Expr.Labels (𝐏) (𝐫𝐝) ((𝐔).toMirrors (dropReads Q chiE))) (hμ : LabOne _ μ)
    (hr : CrossLayerReads Z.length ns _ μ) (hP : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    plusCrossChiW X (plusCrossShpOf X (rotSideColours (concreteCat X) oR ++ rotSideColours (concreteCat X) oL)) Z ns = some (eval (𝐂) _ μ hμ hP) := by
  obtain ⟨u₁, v₁, w₁, e₁, e₂, pf, pg, hf, hg, hE, -⟩ := expandVars_comp_inv hχ
  obtain ⟨a, b, uL, vL, eIR, eL, pf₁, pf₂, hIR, hL, hE₁, -⟩ := expandVars_tensor_inv hf
  obtain ⟨uR, vR, c, d, eR, eIL, pg₁, pg₂, hR, hIL, hE₂, -⟩ := expandVars_tensor_inv hg
  cases hE₁
  obtain ⟨hIRo, haR⟩ := fOne_id_side (X := X) (wsr := wsr) oR hIR
  obtain ⟨hILo, hcL⟩ := fOne_id_side (X := X) (wsr := wsr) oL hIL
  have hab := Expr.IdOnly.eq (plusMirDrop X eIR) hIRo
  have hcd := Expr.IdOnly.eq (plusMirDrop X eIL) hILo
  subst b
  subst d
  have hmid : uR ++ c = a ++ vL :=
    (congrArg (fun E : Σ u v, OExpr (𝐔).signature u v => E.1) hE₂).symm
  have hs : (⟨u, v, chiE⟩ : Σ u v, OExpr (𝐔).signature u v) =
      ⟨_, _, Expr.comp (Expr.tensor eIR eL) (castSource hmid (Expr.tensor eR eIL))⟩ :=
    hE.trans (sigma_comp rfl (hE₂.trans (Record.Direct.sigma_castSource hmid _).symm))
  have hfχ := gate_forced_chi (concreteCat X) wsr
    (plusCrossChiShape_rotWrap (concreteCat X) wsr oR oL p)
  have hUL : Expr.Untwisted (𝐓𝐋𝐔).σ eL := plusX_expandVars_untwisted X (routeTyping X)
    (concExtra X) (𝐖) _ hfχ.1.2 hL
  have hUR : Expr.Untwisted (𝐓𝐋𝐔).σ eR := plusX_expandVars_untwisted X (routeTyping X)
    (concExtra X) (𝐖) _ hfχ.2.1 hR
  have pL := wordPerm_eq_of_untwisted eL hUL
  have pR := wordPerm_eq_of_untwisted eR hUR
  obtain ⟨hlen, hLv⟩ := fOne_side_eval (X := X) (wsr := wsr) oL hp hpw hZ hZo hL
  obtain ⟨-, hRv⟩ := fOne_side_eval (X := X) (wsr := wsr) oR hp hpw hZ hZo hR
  have hdrop := dropReads_eq_readDropK Q (𝐏𝐜) chiE hk
  have hs1 := sigma_mapSig_readDropK (S := (𝐔).signature) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (𝐏𝐜) hs
  erw [mapSig_readDropK_rotShape] at hs1
  have hs2 := (congrArg (fun e => (⟨u, v, (𝐔).toMirrors e⟩ : Σ a b, Expr (𝐒) a b)) hdrop).trans hs1
  obtain ⟨μ', hμ', hP', hlr, hev⟩ := eval_of_sigma (𝐂) hs2 μ hμ hP
  obtain ⟨ℓL, hlL, ℓR, hlR, hrL, hrR, hstep⟩ :=
    eval_rotShape_layers (𝐂) (plusMirDrop X eIR) (plusMirDrop X eL) (plusMirDrop X eR) (plusMirDrop X eIL)
      hIRo hILo hmid Z.length ns hlen μ' hμ' (hlr _ hr) pL pR
  have hvalL := hLv ns ℓL hlL hrL pL
  have hvalR := hRv ns ℓR hlR hrR pR
  refine Eq.trans ?_ (congrArg some (hev.trans hstep)).symm
  have hem : uR ++ (𝐰 oL) = (𝐰 oR) ++ vL := by rw [← haR, ← hcL]; exact hmid
  have result := fOne_rot_collect (X := X) oR oL hne Z ns (eval (𝐂) (plusMirDrop X eR) ℓR hlR pR)
    (eval (𝐂) (plusMirDrop X eL) ℓL hlL pL) hem hvalR hvalL
  rw [← haR, ← hcL] at result
  exact result


end Plus
end SymPlGH.Paper.Section14Record
