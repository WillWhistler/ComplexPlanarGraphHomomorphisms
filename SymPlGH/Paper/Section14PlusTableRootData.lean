module

public import SymPlGH.Paper.Section14PlusTableRootCore
public import SymPlGH.Paper.Section14PlusC1HprogFinal
public import SymPlGH.Paper.Section14PlusC1EntryTi
public import SymPlGH.Paper.Section14PlusDiscKeyConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilyVarRoot
public import SymPlGH.Paper.Section14PlusC1ExQFin
public import SymPlGH.Paper.Section14PlusC1ExFinQ
public import SymPlGH.Paper.Section14PlusC1EntryInputs
public import SymPlGH.Paper.Section14PlusBankSeamTop
public import SymPlGH.Paper.Section14PlusBankTop
public import SymPlGH.Paper.Section14PlusC1RowsBound
public import SymPlGH.Paper.Section14PlusLayoutProgs
public import SymPlGH.Paper.Section14PlusKindProgs
public import SymPlGH.Paper.Section14PlusFoldShapes
public import SymPlGH.Paper.Section14PlusCodeRange
public import SymPlGH.Paper.Section14PlusConsInside
public import SymPlGH.Paper.Section14PlusQsMask
public import SymPlGH.Paper.Section14PlusPresEntry
public import SymPlGH.Paper.Section14PlusWrapStageDispatchK
public import SymPlGH.Paper.Section14PlusHidRCongruent
public import SymPlGH.Paper.Section14PlusRootTopQ
public import SymPlGH.Paper.Section14PlusKeyRootGate
public import SymPlGH.Paper.Section14PlusReadLiftCopy
public import SymPlGH.Paper.Section14PlusTableHcongRoot
public import SymPlGH.Paper.Section14PlusFoldTextClose
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusRootInputBeta
public import SymPlGH.Paper.Section14PlusRootInputEx
public import SymPlGH.Paper.Section14PlusRootInputLinked
public import SymPlGH.Paper.Section14PlusLiftDetachedInst
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14PlusWrapFamilyIndexP
public import SymPlGH.Paper.Section14PlusConsRoot
public import SymPlGH.Paper.Section14PlusRootTop
public import SymPlGH.Paper.Section14PlusWSh

/-!
# Lemma 14.36 at the table of `D⁺`: the data of the root

The data of the instance `plusTable_14_36_rootCore` at a route: the programs of the entries of the list at the root
with seams, the keys with names of the entries of Rule 1 (`c1KeyFinP'`), the arrangements and the bank of the entries
of Rule 1, the shapes and the table of the codes of the fold (`plusFoldOut`), the layout programs of the labels, and
the choices of the wraps (`plusWrapKindDispatchKP`), with the number `rootDataR` of the labels past every bound:
`plusTable_14_36_rootData`, whose only premises are the facts of the entries of Rule 1 at the programs of their signs
and positions, and the facts of the wraps at their programs of the indices.
-/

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

/-! ## The slots, the sorts and the defaults -/

/-- **Every sort of the typed datum of the expansion has a slot.** -/
theorem rootData_slots_pos (s : (plusTD X (routeTyping X) (concExtra X)).sorts) :
    0 < (plusTD X (routeTyping X) (concExtra X)).family.slotCount (plusTD X (routeTyping X) (concExtra X)).sort s := by
  rw [(plusTD X (routeTyping X) (concExtra X)).full]
  refine Fintype.card_pos_iff.mpr ?_
  change Nonempty ((Record.Direct.routeCodes X).X (LocalCode.forget _))
  exact routeX_nonempty X _

/-- **The sort of the root data**: the sort of the typed letter of the first letter of the datum at the lift `1`. -/
def rootDataSort : (𝐓𝐃).sorts :=
  (𝐓𝐃).letterSort (plusLift X (routeTyping X) (concExtra X)
    ⟨0, by have := routeNames_pos X (routeTyping X); show 0 < 2 * (routeKeyData X (routeTyping X)).names.length; omega⟩)

/-- **The slot of the root data**: the first slot of the sort `rootDataSort`. -/
def rootDataSlot : 𝐒𝐥 :=
  ⟨(𝐓𝐃).sortFrameCode Finset.univ (rootDataSort X) (Finset.mem_univ _),
    ⟨0, rootData_slots_pos X _⟩⟩

/-- **The default position of a start**: the first slot of the sort of its code. -/
def rootDataDflt : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE []).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE []).code s)) :=
  fun _ _ _ _ _ => ⟨0, rootData_slots_pos X _⟩

/-- The slot `0` of the slot width. -/
def rootDataS₁ : Fin 𝐝 := ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩

/-! ## The parameters of the labels -/

/-- The number of slots of the codes of the labels. -/
def rootDataK : ℕ := (plusSlotsL X).length + 1

/-- The number of the slots of the labels of the keys. -/
def rootDataKp (H : Section14ConcreteParts X Cp W) : ℕ :=
  (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length)

/-- The number of the labels of the names. -/
def rootDataM (H : Section14ConcreteParts X Cp W) : ℕ := c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X))

/-- The first factor of the labels of the keys. -/
def rootDataR₁ : ℕ := 𝐝 ^ rootDataKp X H

/-- The second factor of the labels of the keys. -/
def rootDataR₂ : ℕ := textLabelCount 𝐓𝐃 ^ rootDataM X H

/-- The number of the codes of the directions. -/
def rootDataND : ℕ := (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (𝐓𝐃).Perms

/-- **The number of the labels of the fold**: past every bound of the labels, the codes and the choices. -/
def rootDataR : ℕ :=
  𝐝 ^ rootDataK X + rootDataR₁ X H * rootDataR₂ X H + rootDataND X Cp₀ finite +
    Fintype.card (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) *
      rootDataND X Cp₀ finite ^ rootDataND X Cp₀ finite + 2

instance rootDataR_neZero : NeZero (rootDataR X H Cp₀ finite) := ⟨by unfold rootDataR; omega⟩

theorem rootData_hK : 𝐝 ^ rootDataK X ≤ rootDataR X H Cp₀ finite := by unfold rootDataR; omega
theorem rootData_hK1 : 1 ≤ rootDataK X := by unfold rootDataK; omega
theorem rootData_hKS : (plusSlotsL X).length ≤ rootDataK X := by unfold rootDataK; omega
theorem rootData_hKp : 𝐝 ^ rootDataKp X H ≤ rootDataR₁ X H := le_refl _
theorem rootData_hM : textLabelCount 𝐓𝐃 ^ rootDataM X H ≤ rootDataR₂ X H := le_refl _
theorem rootData_h12 : rootDataR₁ X H * rootDataR₂ X H ≤ rootDataR X H Cp₀ finite := by unfold rootDataR; omega
theorem rootData_hD : rootDataND X Cp₀ finite ≤ rootDataR X H Cp₀ finite := by unfold rootDataR; omega
theorem rootData_hrC :
    Fintype.card (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) *
      rootDataND X Cp₀ finite ^ rootDataND X Cp₀ finite ≤ rootDataR X H Cp₀ finite := by unfold rootDataR; omega
theorem rootData_hr2 : 2 ≤ rootDataR X H Cp₀ finite := by unfold rootDataR; omega
theorem rootData_hMB : c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X)) ≤ rootDataM X H := le_refl _
theorem rootData_hKB : (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) ≤ rootDataKp X H := le_refl _

/-! ## The programs of the entries -/

/-- The entries of the list at the root with seams. -/
abbrev rootDataEp := (plusRunEntriesH'_exists X H).choose

/-- The positions of the legs, the local tensors, the numbers of the variables and the positions of the entries. -/
abbrev rootDataLegPos := (c1EntryTi_exists X H).choose
abbrev rootDataLamC := (c1EntryTi_exists X H).choose_spec.choose
abbrev rootDataCs := (c1EntryTi_exists X H).choose_spec.choose_spec.choose
abbrev rootDataPos := (c1EntryTi_exists X H).choose_spec.choose_spec.choose_spec.choose

/-- The keys of the disc of the root. -/
abbrev rootDataKD := (plusDiscKeysTokP_exists X H.concrete H.mapCosts).choose

/-- The numbers of the variables at a position. -/
abbrev rootDataJs := (c1DiscJs_exists X H).choose

/-- The turn numbers (read only through their parity). -/
def rootDataFP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  constant (prodBitEncoding (InputBits D) NB) NB 0

/-- **The program of the keys with names of the entries of Rule 1.** -/
abbrev rootDataKey := c1KeyFinP' X H (rootDataLegPos X H) (rootDataLamC X H) (rootDataCs X H) (rootDataPos X H)
  (rootDataKD X H) rootDataFP (rootDataJs X H) (c1CapLegP₀ X H) (c1HidQ1P X H)

/-- The arrangements of the entries of Rule 1. -/
abbrev rootDataArr := (c1EntryArr_exists X H).choose

/-- **The bank**: its size, its classes, its programs and the top labels. -/
abbrev rootDataNb : ℕ := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose
abbrev rootDataBrep := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose
abbrev rootDataBankQ := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose
abbrev rootDataNodesL := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose_spec.choose
abbrev rootDataNoneF := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose_spec.choose_spec.choose
abbrev rootDataLamTop :=
  (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
instance rootDataNb_neZero : NeZero (rootDataNb X H Cp₀ finite hcoupon) :=
  ⟨(c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.ne'⟩

/-- The masks of the colour slots of the entries. -/
abbrev rootDataQs := c1EntryQsP X H

/-- The prescriptions of the codes and names of the local tensors of the entries. -/
abbrev rootDataPres := c1PresEntryP X H (rootDataLegPos X H) (rootDataLamC X H) (rootDataCs X H) (rootDataPos X H)
  (rootDataKD X H) rootDataFP (rootDataJs X H) (rootDataR₁ X H) (rootDataR₂ X H) (rootDataR X H Cp₀ finite)
  (rootDataKp X H) (rootDataM X H) (rootDataSort X)

/-- **The program of the bank**: the classes of the local tensors of the entries of Rule 1. -/
abbrev rootDataBankP :=
  letI : NeZero (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose := rootDataNb_neZero X H Cp₀ finite hcoupon
  c1BankP X (rootDataR X H Cp₀ finite) (rootDataBankQ X H Cp₀ finite hcoupon)
  (rootDataNodesL X H Cp₀ finite hcoupon) (rootDataNoneF X H Cp₀ finite hcoupon) (rootDataArr X H)
  (rootDataQs X H) (rootDataPres X H Cp₀ finite)

/-- The legs and kinds of the entries of Rule 1. -/
abbrev RootDataEx := C1LegExQ X (c1LegDk X) (rootDataKp X H) (rootDataM X H)

/-- The program of the legs and kinds of the entries of Rule 1. -/
abbrev rootDataExP := c1ExFinQP X H (rootDataLegPos X H) (rootDataLamC X H) (rootDataCs X H) (rootDataPos X H)
  (rootDataKD X H) rootDataFP (rootDataJs X H) (c1CapLegP₀ X H) (c1HidQ1P X H) (rootDataSort X)
  (rootDataKp X H) (rootDataM X H)

/-- The items of the lines of the entries of Rule 1. -/
abbrev rootDataItemsF := c1ItemsFQ X (rootDataR₁ X H) (rootDataR₂ X H) (rootDataSort X) (r' := rootDataR X H Cp₀ finite)
  (Dn := c1LegDk X) (Kp := rootDataKp X H) (M := rootDataM X H)

/-- The tails of the lines of the entries of Rule 1. -/
abbrev rootDataTailF := c1TailFQ X (rootDataR₁ X H) (rootDataR₂ X H) (rootDataSort X) (r' := rootDataR X H Cp₀ finite)
  (Dn := c1LegDk X) (Kp := rootDataKp X H) (M := rootDataM X H)

/-- The number of the keys with names of the entries of Rule 1. -/
abbrev rootDataKeyP := rootDataKey X H

/-- The bound of the lengths of the rows of the entries of Rule 1. -/
abbrev rootDataHbA : ℕ := (c1RowsInP_length_bound X (ep := rootDataEp X H) (arrP := rootDataArr X H) H
  (r' := rootDataR X H Cp₀ finite) (plusIsAP X)).choose

/-- The shapes of the entries of Rule 1. -/
abbrev RootDataCode := PlusC1Code X (routeTyping X) (concExtra X) (N := c1SharedN X) (Dn := c1ArrDn X)
  (r := rootDataR X H Cp₀ finite) (nb := rootDataNb X H Cp₀ finite hcoupon) (Ex := RootDataEx X H)

/-- The shapes of the discs of the fold. -/
abbrev rootDataSh := plusFoldShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow
  (rootDataR X H Cp₀ finite) (RootDataCode X H Cp₀ finite hcoupon)

/-- The top table of the entries of Rule 1. -/
abbrev rootDataTopF := plusC1TopF X (routeTyping X) (concExtra X) (plusFoldDirP X Cp₀ finite (r' := rootDataR X H Cp₀ finite))
  (plusFoldTop X (r' := rootDataR X H Cp₀ finite)) (rootDataLamTop X H Cp₀ finite hcoupon)
  (rootDataItemsF X H Cp₀ finite) (rootDataTailF X H Cp₀ finite)
  (N := c1SharedN X) (Dn := c1ArrDn X) (nb := rootDataNb X H Cp₀ finite hcoupon)

/-- **The table of the codes of the fold.** -/
abbrev rootDataOut := plusFoldOut X Cp₀ finite (rootData_hD X H Cp₀ finite)
  (plusFoldDirP X Cp₀ finite (r' := rootDataR X H Cp₀ finite)) (plusFoldTop X (r' := rootDataR X H Cp₀ finite))
  (rootDataBrep X H Cp₀ finite hcoupon) (rootDataItemsF X H Cp₀ finite) (rootDataTailF X H Cp₀ finite)
  (rootDataHbA X H Cp₀ finite) (rootDataTopF X H Cp₀ finite hcoupon) (N := c1SharedN X) (Dn := c1ArrDn X)

end SymPlGH.Paper.Section14Record
