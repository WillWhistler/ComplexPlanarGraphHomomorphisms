module

public import SymPlGH.Paper.Section14PlusTableRootData
public import SymPlGH.Paper.Section14PlusConsRoot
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

set_option maxHeartbeats 1800000 in
/-- The domain link at every root, for an arbitrary list of group words. -/
theorem plusRoot_wrap_domain (words : List GroupWordNode) (s₁ : Fin 𝐝) :
    PlusWrapDomLink X H words s₁ :=
  plusRootRunOf_dom_run X H.concrete words
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    s₁ (fun _ _ _ h => plusDiscText_starts H h) H rfl rfl rfl
    (fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot s₁)
    (fun _ _ _ h => liftParts_detached_instance (plusSeamCands X)
      (p2_run_facts H h (plusRunDisc_at X H h)).1.value)


variable (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
  (entsP : Program (Input D) (List (FoldDiscEntry (𝐒𝐡).count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits (𝐒𝐡).count)))
  (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop)

set_option maxHeartbeats 2500000 in
/-- The two wrap properties hold at every choice of the entries, the default and the top predicate. -/
theorem plusRoot_wrap_direct :
    PlusRootWrapFacts X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) (plusIsBP X) 𝐤 [] 𝐬
      (rootData_hK X H Cp₀ finite) (rootData_hK1 X) (rootData_hKS X)
      (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite) 𝐥 𝐒𝐡 entsP 𝐭𝐜 𝐒₀ e₀
      (𝐰 e₀) (rootDataOut X H Cp₀ finite hcoupon) (rootDataDflt X)
      (rootData_hD X H Cp₀ finite) (rootDataS₁ X) Q 𝐬𝐰
      𝐫𝐨 𝐚 𝐫𝐢 𝐬𝐢 (rootData_hrC X H Cp₀ finite) :=
  plusRootWrapFacts_run X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) (plusIsBP X) 𝐤 [] 𝐬
      (rootData_hK X H Cp₀ finite) (rootData_hK1 X) (rootData_hKS X)
      (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite) 𝐥 𝐒𝐡 entsP 𝐭𝐜 𝐒₀ e₀
      (rootDataOut X H Cp₀ finite hcoupon) (rootDataDflt X)
      (rootData_hD X H Cp₀ finite) (rootDataS₁ X) Q 𝐬𝐰
      (fun y hy => of_decide_eq_true ((plusIsBP_run X y).symm.trans hy)) 𝐢
      (rootData_hrC X H Cp₀ finite) 𝛚₀
      (plusFoldOut_shWP X Cp₀ finite (N := c1SharedN X) (Dn := c1ArrDn X)
        (rootData_hD X H Cp₀ finite) (rootDataBrep X H Cp₀ finite hcoupon)
        (rootDataItemsF X H Cp₀ finite) (rootDataTailF X H Cp₀ finite)
        (rootDataHbA X H Cp₀ finite) (rootDataLamTop X H Cp₀ finite hcoupon))
      𝐛 (plusDiscBaseD_run X H Cp₀ finite hcoupon 𝐞 (plusIsAP X) 𝐤 𝐬 𝐫)
      (rootData_hr2 X H Cp₀ finite) (plusRoot_wrap_domain X H [] (rootDataS₁ X))
      (fun x _ _ _ => (plusRunEntriesH'_exists X H).choose_spec x)
      (fun r t => rootDataDflt X r t.toOn) H.mapCosts (plusWrap_inside_exists X H []).choose_spec


end SymPlGH.Paper.Section14Record
