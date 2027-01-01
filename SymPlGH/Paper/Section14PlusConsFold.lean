module

public import SymPlGH.Paper.Section14PlusTableRootData
public import SymPlGH.Paper.Section14PlusConsDirect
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

/-- Rule 1 at the root with the concrete bank. -/
abbrev plusRootConvA :=
  plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding (𝐒𝐡).count) 𝐬𝐀).comp
    (c1ShapeP X 𝐚𝐫𝐫 𝐛𝐩 𝐞𝐱)) (c1LocBaseP X) (c1RowsInP X 𝐚𝐫𝐫 (r := 𝐫) 𝐞)
    (c1PcInP X 𝐚𝐫𝐫 𝐛𝐩 𝐞𝐱 𝐞 𝐃𝐢𝐫 𝐭𝐨𝐩 𝐛𝐫 𝐢𝐭 𝐭𝐥 𝐛𝐏 𝐥𝐏)

/-- All three rules at the root with seams. The extra front list is queried only at the excluded tag. -/
abbrev plusRootConvAll :=
  plusKindSelP X (plusIsAP X) (plusIsBP X) (plusRootConvA X H Cp₀ finite hcoupon)
    (plusWrapConvRP X 𝐒𝐡 𝐬𝐰 𝐫𝐨 𝐚 𝐫𝐢 𝐬𝐢)
    (plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding (𝐒𝐡).count) 𝐬𝐂).comp (plusC3CodeP X))
      (plusC3LocBaseP X) (plusC3RowsP X 𝐞 𝐫 (constant _ _ [])) (plusC3PiecesP X 𝐞 𝐛 𝐫 (constant _ _ [])))

/-- The entries of the three rules. -/
abbrev plusRootEntsAll := plusRunFoldP X H.concrete 𝐙
  (plusEntsP X 𝐞 (plusRootConvAll X H Cp₀ finite hcoupon))

local notation "𝐄" => plusRootEntsAll X H Cp₀ finite hcoupon

theorem plusRootEntsAll_length (x : Input D) :
    ((𝐄).run x).length = (plusRunList' X H.concrete (plusSeamCands X) x).length := by
  refine plusRunFoldP_length' X H.concrete (plusSeamCands X) 𝐙
    (plusEntsP X 𝐞 (plusRootConvAll X H Cp₀ finite hcoupon)) ?_ x
  intro y r root h
  rw [plusEntsP_run, List.length_mapIdx]
  exact (congrArg List.length ((plusRunEntriesH'_exists X H).choose_spec y)).trans (List.length_map _)

local notation "𝐜₁" => plusC1ChooseP X H 𝐞 (plusIsAP X) 𝐤 𝐬 (rootData_hK X H Cp₀ finite)
  (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite)
local notation "𝐜₃" => plusC3ChooseP X 𝐞 𝐞₀ (plusBendCodeP X Cp₀ finite 𝐡𝐃)
local notation "𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := 𝐥)
  (Sh := 𝐒𝐡) (entsP := 𝐄) (topC := 𝐭𝐜) (s₀ := 𝐒₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- Directions computed from the entries. -/
abbrev plusRootFoldCode := plusDirCodes X H.concrete 𝐒𝐡 𝐆
  (plusChooseP X 𝐞 𝐞₀ (plusIsAP X) (plusIsBP X) 𝐜₁ (𝐰 𝐞₀) 𝐜₃) 𝐨𝐮𝐭

/-- The top label equation at an entry. -/
abbrev plusRootFoldQ (x : Input D) (t : ℕ) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) : Prop :=
  𝐭𝐨𝐩 (plusRootFoldCode X H Cp₀ finite hcoupon x t z) =
    plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) 𝐝𝐟 H.concrete rd x
      ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X))
      z (words := [])


end SymPlGH.Paper.Section14Record
