module

public import SymPlGH.Paper.Section14PlusKeyFOneSide
public import SymPlGH.Paper.Section14PlusKeyFOneAtoms

/-! # The active side of a rotation at the actual colour crossings -/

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


set_option maxHeartbeats 1300000 in
/-- The two colour wires of an active side pass the whole word. -/
theorem plusCrossSideW_eval (sp : RotSide (plusDataAt X (routeTyping X) (concExtra X)))
    {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr) {Z : Word}
    (hpw : portWordAt (𝐖) p = Z)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (hZo : ∀ a ∈ Z, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {u v : List (Fin (𝐔).letters)} {chiE : OExpr (𝐔).signature u v} {pχ : List ℕ}
    (hχ : CExpr.expandVars (𝐗) (𝐖) (flatten (concreteCat X) wsr (sideChi (concreteCat X) wsr p (some sp))) =
      some (⟨u, v, chiE⟩, pχ))
    : u = [𝐥𝐨 (𝐀 sp.side true), 𝐥𝐨 (𝐀 sp.side false)] ++ Z.map (𝐥𝐨) ∧
      v = Z.map (𝐥𝐨) ++ [𝐥𝐨 (𝐀 sp.side true), 𝐥𝐨 (𝐀 sp.side false)] ∧
      (readSlots (plusMirDrop X chiE)).length = 4 * Z.length ∧
      ∀ (ns : ℕ → ℕ) (μ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X chiE)) (hμ : LabOne _ μ),
      CrossLayerReads Z.length ns _ μ → ∀ hP : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v,
        plusCrossSideW X sp.side Z ns = some (eval (𝐂) _ μ hμ hP) := by
  let s := sp.side
  obtain ⟨E₁, hE₁⟩ := Option.isSome_iff_exists.mp (plusTable_colour_isSome (X := X) s (old_dualWord hZo))
  obtain ⟨E₂, hE₂⟩ := Option.isSome_iff_exists.mp (plusTable_colour_isSome (X := X) s hZo)
  have hx := expandVars_sideChi_some_word (concreteCat X) wsr (𝐗) p sp (Z := Z)
    (expandVars_crossRight_word (concreteCat X) wsr (𝐗) s false hpw
      (expandVars_crossPinv_word (concreteCat X) wsr (𝐗) s false hp hpw (rc := readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) Z)
        rfl hE₁ (rk := wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) Z) rfl))
    (expandVars_crossDualExpr_word (concreteCat X) wsr (𝐗) s hpw
      (cA := readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) [𝐀 s false]) rfl
      (expandVars_crossLeft_word (concreteCat X) wsr (𝐗) s false hp hpw hE₂)
      (kA := wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) [𝐀 s false]) rfl)
  have hs := (Prod.mk.inj (Option.some.inj (hχ.symm.trans hx))).1
  have hf := gate_forced_chi (concreteCat X) wsr
    (plusCrossChiShape_rotWrap (concreteCat X) wsr none (some sp) p)
  have hU : Expr.Untwisted (𝐓𝐋𝐔).σ chiE := plusX_expandVars_untwisted X (routeTyping X)
    (concExtra X) (𝐖) _ hf.1.2 hχ
  have hU' := transfer_sigma (fun _ _ e => Expr.Untwisted (𝐓𝐋𝐔).σ e) hs hU
  have hXR := hU'.1.2
  have hpv := hXR.1.1
  have hUrc := hpv.1.1
  have hp2 := (untwisted_castSource_iff _ _ _).mp hpv.2
  have hUE₁ := hp2.1.2.1
  have hUrk := ((untwisted_castSource_iff _ _ _).mp hp2.2).2.2
  have hq2 := (untwisted_castSource_iff _ _ _).mp hU'.2
  have hXD := hq2.1
  have hUcA := hXD.1.2.2
  have hq3 := (untwisted_castSource_iff _ _ _).mp hXD.2
  have hUE₂ := hq3.1.2.1.1.2
  have hUkA := ((untwisted_castSource_iff _ _ _).mp hq3.2).1
  have hs1 := sigma_mapSig_readDropK (S := (𝐔).signature) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (𝐏𝐜) hs
  erw [mapSig_readDropK_sideChiGXW_word] at hs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu := congrArg (fun e => e.1) hs
    simp only [List.nil_append, List.append_nil] at hu
    exact hu
  · have hv := congrArg (fun e => e.2.1) hs
    simp only [List.nil_append, List.append_assoc, List.singleton_append] at hv
    exact hv
  · refine (congrArg (fun e => (readSlots e.2.2).length) hs1).trans ?_
    exact length_readSlots_sideChiGXW_word _ _ _ _ _ _ Z.length (plusAtom_readCup_length hZ _)
      (plusAtom_table_nil s (old_dualWord hZo) hE₁ _ _) (plusAtom_readCap_length hZ _) (plusAtom_colourCup_nil s)
      (plusAtom_table_nil s hZo hE₂ _ _) (plusAtom_colourCap_nil s) _
  intro ns μ hμ hr hP
  obtain ⟨μ', hμ', hP', hlr, hev⟩ := eval_of_sigma (𝐂) hs1 μ hμ hP
  refine Eq.trans ?_ (congrArg some hev).symm
  obtain ⟨ℓrc, hlrc, ℓE₁, hlE₁, ℓrk, hlrk, ℓcA, hlcA, ℓE₂, hlE₂, ℓkA, hlkA, hrrc, hrrk, heq⟩ :=
    exists_eval_sideChiGXW_word (𝐂) _ _ _ _ _ _ Z.length ns (plusAtom_readCup_length hZ _)
      (plusAtom_table_nil s (old_dualWord hZo) hE₁ _ _) _ μ' hμ' hP' (hlr _ hr)
      (wordPerm_eq_of_untwisted _ hUrc) (wordPerm_eq_of_untwisted _ hUE₁)
      (wordPerm_eq_of_untwisted _ hUrk) (wordPerm_eq_of_untwisted _ hUcA) (wordPerm_eq_of_untwisted _ hUE₂)
      (wordPerm_eq_of_untwisted _ hUkA)
  refine Eq.trans ?_ (congrArg some heq).symm
  have hRC := fOne_evalRC (X := X) Z ns hZ (List.map_append ..) ℓrc hlrc hrrc (wordPerm_eq_of_untwisted _ hUrc)
  have hRK := fOne_evalRK (X := X) Z ns hZ (List.map_append ..) ℓrk hlrk hrrk (wordPerm_eq_of_untwisted _ hUrk)
  have hEv₁ := fOne_evalE (X := X) s (old_dualWord hZo) hE₁ _ _ ℓE₁ hlE₁ (wordPerm_eq_of_untwisted _ hUE₁)
  have hEv₂ := fOne_evalE (X := X) s hZo hE₂ _ _ ℓE₂ hlE₂ (wordPerm_eq_of_untwisted _ hUE₂)
  have hCA := fOne_evalCA (X := X) s ℓcA hlcA (wordPerm_eq_of_untwisted _ hUcA)
  have hKA := fOne_evalKA (X := X) s ℓkA hlkA (wordPerm_eq_of_untwisted _ hUkA)
  unfold plusCrossSideW plusCrossXRW plusCrossXDW
  rw [hRC, hRK, hEv₁, hEv₂, hCA, hKA]
  rfl


end Plus
end SymPlGH.Paper.Section14Record
