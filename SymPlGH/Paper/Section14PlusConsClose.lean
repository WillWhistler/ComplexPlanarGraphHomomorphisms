module

public import SymPlGH.Paper.Section14PlusTableRootData
public import SymPlGH.Paper.Section14PlusConsFold
public import SymPlGH.Paper.Section14PlusRootTop
public import SymPlGH.Paper.Section14PlusWSh
public import SymPlGH.Paper.Section14PlusC3RootGivenRun
public import SymPlGH.Paper.Section14PlusDiscFamilyRowRoot

/-! # Lemma 14.36. Root inputs at the concrete programs. -/


@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon


/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) :
    Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)

attribute [local irreducible] plusTD plusCore routeKeyData

local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐫" => rootDataR X H Cp₀ finite
local notation "𝐞" => rootDataEp X H
local notation "𝐤" => rootDataKey X H
local notation "𝐬" => rootDataSlot X
local notation "𝐛" => plusDiscBaseD X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫
local notation "𝐥" => plusLabUnitP X H 𝐞 (plusIsAP X) 𝐤 𝐬
local notation "𝐒𝐡" => rootDataSh X H Cp₀ finite hcoupon
local notation "𝐭𝐜" => fun k => plusFoldTop X (r' := 𝐫) k = 1
local notation "𝐒₀" => plusFoldSh₀ (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow 𝐫
  (RootDataCode X H Cp₀ finite hcoupon)
local notation "𝐬𝐰" => plusFoldShWP X (N := c1SharedN X) (Dn := c1ArrDn X)
  (nb := rootDataNb X H Cp₀ finite hcoupon) (Ex := RootDataEx X H) (r' := 𝐫)
local notation "𝐢" => (plusWrap_inside_exists X H []).choose
local notation "𝐰" e₀:max => (plusWrapKindDispatchKP X 𝐞 e₀ (plusWrapBandChooseP X H.concrete Cp₀ finite hcoupon 𝐞 e₀ (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm 𝐢 (rootData_hrC X H Cp₀ finite) id) (plusWrapConsChooseP X H.concrete Cp₀ finite hcoupon 𝐞 e₀ (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) (plusCrossLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm) 𝐢 (rootData_hrC X H Cp₀ finite) id) (plusWrapNilChooseP X 𝐞 e₀ (rootData_hrC X H Cp₀ finite) id))
local notation "𝐫𝐨" => (plusWrapRowsP X 𝐞 (r' := 𝐫) (fun c : Fin 𝐫 => plusWrapChoiceStation ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) 𝛚₀ c))
local notation "𝐚" => plusWrapAoIdxWP X H Cp₀ finite hcoupon 𝐬 (rootData_hK X H Cp₀ finite) (rootData_hKS X)
local notation "𝐫𝐢" => plusWrapRIdxP X 𝐞 (r' := 𝐫) (plusClassRep X (routeTyping X) (concExtra X)) 𝐛
local notation "𝐬𝐢" => plusWrapSIdxWP X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 (r' := 𝐫)

local notation "𝐚𝐫𝐫" => rootDataArr X H
local notation "𝐛𝐩" => rootDataBankP X H Cp₀ finite hcoupon
local notation "𝐞𝐱" => rootDataExP X H
local notation "𝐛𝐫" => rootDataBrep X H Cp₀ finite hcoupon
local notation "𝐢𝐭" => rootDataItemsF X H Cp₀ finite
local notation "𝐭𝐥" => rootDataTailF X H Cp₀ finite
local notation "𝐭𝐟" => rootDataTopF X H Cp₀ finite hcoupon
local notation "𝐡𝐃" => rootData_hD X H Cp₀ finite
local notation "𝐡𝐀" => rootDataHbA X H Cp₀ finite
local notation "𝐨𝐮𝐭" => rootDataOut X H Cp₀ finite hcoupon
local notation "𝐃𝐢𝐫" => plusFoldDirP X Cp₀ finite (r' := 𝐫)
local notation "𝐭𝐨𝐩" => plusFoldTop X (r' := 𝐫)
local notation "𝐥𝐏" => plusLabKeyIdxP X H 𝐞 𝐬 𝐫
local notation "𝐛𝐏" => plusDiscBaseP X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫
local notation "𝐝𝐟" => rootDataDflt X
local notation "𝐬₁" => rootDataS₁ X
local notation "𝐞₀" => (((0, [], [], [], none), 𝛚₀) : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
local notation "𝐀" => RootDataCode X H Cp₀ finite hcoupon
local notation "𝐊" => (routeLetters X).K.K
local notation "𝐕" => (plusML X (routeTyping X) (concExtra X)).PRow
local notation "𝐬𝐀" => plusFoldShA 𝐊 𝐕 𝐫 𝐀
local notation "𝐬𝐂" => plusFoldShC 𝐊 𝐕 𝐫 𝐀
local notation "𝐙" => plusFoldSh₀z 𝐊 𝐕 𝐫 𝐀
local notation "𝐍" => plusClassRep X (routeTyping X) (concExtra X)
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := 𝐬₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐄" => plusRootEntsAll X H Cp₀ finite hcoupon
local notation "𝐜₃" => plusC3ChooseP X 𝐞 𝐞₀ (plusBendCodeP X Cp₀ finite 𝐡𝐃)
local notation "𝐐" => plusRootFoldQ X H Cp₀ finite hcoupon
local notation "𝐭𝐦" => rootDataLamTop X H Cp₀ finite hcoupon

set_option maxHeartbeats 2800000 in
/-- The support witness at the root, given the C1 facts at the chosen bank. -/
theorem plusTable_14_36_rootFromBank
    (hC1 : PlusRootC1Facts X H (rootDataEp X H) (plusIsAP X) (rootDataKey X H) [] (rootDataSlot X)
      (rootData_hK X H Cp₀ finite) (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite) (rootDataS₁ X)
      (rootDataArr X H) (rootDataBankP X H Cp₀ finite hcoupon) (rootDataExP X H) (rootDataBrep X H Cp₀ finite hcoupon)
      (rootDataItemsF X H Cp₀ finite) (rootDataTailF X H Cp₀ finite) (rootDataLamTop X H Cp₀ finite hcoupon)) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have hep : ∀ x, (rootDataEp X H).run x =
      (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x) :=
    (plusRunEntriesH'_exists X H).choose_spec
  have hHbA := (c1RowsInP_length_bound X (ep := rootDataEp X H) (arrP := rootDataArr X H) H
    (r' := rootDataR X H Cp₀ finite) (plusIsAP X)).choose_spec

  exact plusTable_14_36_rootCore X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) (plusIsBP X) 𝐤 [] 𝐬
    (rootData_hK X H Cp₀ finite) (rootData_hK1 X) (rootData_hKS X)
    (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite)
    𝐥 𝐒𝐡 𝐄 𝐭𝐜 𝐒₀ 𝐞₀ (𝐰 𝐞₀) 𝐨𝐮𝐭 𝐝𝐟 𝐡𝐃 (constant _ _ []) 𝐬𝐂 𝐛 𝐬₁
    (plusRootConvAll X H Cp₀ finite hcoupon) 𝐙 𝐐 (plusRootConvA X H Cp₀ finite hcoupon)
    𝐚𝐫𝐫 𝐛𝐩 𝐞𝐱 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐛𝐏 𝐥𝐏 𝐬𝐀 𝐬𝐰 𝐫𝐨 𝐚 𝐫𝐢 𝐬𝐢 𝐭𝐦
    (plusLabUnitP_length X H 𝐞 (plusIsAP X) 𝐤 𝐬)
    (plusFold_hH_hidR X H.concrete [] 𝐡𝐦 𝐡𝐟 𝐬 (fun x => (plusNkP X 𝐞 (plusIsAP X) 𝐤).run x))
    (max 𝐡𝐀 1)
    (plusFoldOut_long X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
    (plusFoldOut_sh₀ X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
    (plusRoot_htop_run X H [] 𝐝𝐟 𝐬₁ (plusRootFoldCode X H Cp₀ finite hcoupon))
    (fun x t ht => (plusRootRunOf_gate_laws X H (words := []) 𝐝𝐟 Cp₀ finite 𝐬₁ 𝐡𝐦 𝐡𝐟
      (plusRootReaderCopy4_concrete H) x t ht).pres)
    (plusFold_hcongD_root X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) (plusIsBP X) 𝐤 [] 𝐬
      (rootData_hK X H Cp₀ finite) (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite)
      𝐥 𝐒𝐡 𝐄 𝐭𝐜 𝐒₀ 𝐞₀ (𝐰 𝐞₀) 𝐜₃ 𝐨𝐮𝐭 𝐝𝐟 𝐬₁ 𝐐
      (plusLabUnitP_length X H 𝐞 (plusIsAP X) 𝐤 𝐬)
      (plusFoldOut_sh₀ X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
      (plusFoldOut_lt X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
      (fun _ _ _ => Iff.rfl) (plusRootEntsAll_length X H Cp₀ finite hcoupon))
    (fun x _ _ _ => hep x) rfl rfl rfl
    (plusDiscBaseP_run X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫)
    (c1ItemsFQ_hI X (rootDataR₁ X H) (rootDataR₂ X H) (rootDataSort X))
    (c1TailFQ_hT X (rootDataR₁ X H) (rootDataR₂ X H) (rootDataSort X))
    𝐡𝐀 (plusFoldOut_shA X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
    (fun _ _ _ => Iff.rfl) (plusLabKeyIdxP_run X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫)
    (plusIsAP_run X) (plusFoldText_close_parts X H)
    (fun x r root h t ht ha _ _ _ => hHbA x r root h t ht ha _)
    hC1 (plusWrapRowsP_hrows X H 𝐞 (plusIsAP X) (plusIsBP X)
      (fun c : Fin 𝐫 => plusWrapChoiceStation (rootDataND X Cp₀ finite) 𝛚₀ c))
    (rootData_hrC X H Cp₀ finite) (plusRoot_wrap_direct X H Cp₀ finite hcoupon 𝐞₀ 𝐄 𝐐)
    (plusIsBP_run X) (plusDiscBaseD_run X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫)
    (plusFoldOut_shC X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X) 𝐡𝐃 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐡𝐀 𝐭𝐟)
    (fun _ _ _ h => liftParts_detached_instance (plusSeamCands X)
      (p2_run_facts H h (plusRunDisc_at X H h)).1.value)
    (fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot 𝐬₁)
    (fun _ _ _ _ _ _ tD _ _ => plusDiscAtDataOn_root X tD 𝛚₀)
    (fun _ _ _ _ _ h tD hroot _ => plusDiscText_chain_run' H h tD hroot)


end SymPlGH.Paper.Section14Record
