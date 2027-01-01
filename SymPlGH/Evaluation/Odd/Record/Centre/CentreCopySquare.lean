module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostCentre
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyVacCentralCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSideHostTurn
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortMulRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossReal
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRangeCut
public import SymPlGH.Evaluation.Odd.Record.CrossCutReadings
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Structure.RangePassageCut
public import SymPlGH.Evaluation.Odd.Chains.CentralPointNatural
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Tactic.CategoryTheory.Coherence
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record states of the host commute with the whole turned left action on `d ⊗ dᵛ` (Lemma 15.17)

Lemma 15.17.

A record state `c` of the host word, fixed by the realized projection, central for the realized product of the uncut
host and carried by the realized self-crossing from the left factor to the right one, acts on the record word of
`d ⊗ dᵛ` through the realized left action of the host on `d`, beside `dᵛ` (`RNatCell.hostStateAct`). The realized whole
turned left action `cellWholeLactT e`, in the coordinates of the juxtaposed record words, commutes with this action:
`W (1 ⊗ ζ) = ζ W` (`RNatCell.hostStateAct_square`).

The proof reads in the category of opened words. The realized left action of the host on `d` is a left action of the
realized product crossed by the self-crossing (`RNatCell.wordCellSideRU_modLaw`): the cell law
(`RNatCell.cellSideRU_modLaw`, from `hostTurn_mul` and `cellSideRU_eq_hostTurn`) is realized along the record words,
and the realized identity of the host word, a projection, is absorbed by the realized action. The state is central for
the crossed product (`Chains.centralPoint_crossed_cut`), so its action is natural for the realized action
(`Chains.centralPoint_natural`); the square survives precomposition with the realized projection `e` and right
whiskering by `dᵛ` (`Chains.natural_precomp`, `Chains.natural_whiskerRight`), and the readings are faithful on bimodule
maps (`RecordDatum.wordRd_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A map equal to a bimodule map up to its words is a bimodule map. -/
theorem obimod_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {g : R.OMap u' v'} (h : HEq f g) (hf : R.OBimod laws f) : R.OBimod laws g := by
  subst hu hv
  cases h
  exact hf

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.WH_UH_etc Notation.SXH_eH Notation.mH_2
  Notation.hS'a

/-! ### The cut induced self-crossing of the host is the self-passage of its range vacuum -/

open scoped Notation.BraidedY Notation.sY Notation.wT Notation.wF

set_option hygiene false in
local notation "HW" => (⟨cellWord Y N R' X E (HostY).obj⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "TW" => (⟨cellWord Y N R' X E (wT)⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "FW" => (⟨cellWord Y N R' X E (wF)⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "CWR" => cellWordRead Y N R' X E hK hO

set_option hygiene false in
local notation "MuR" => (SXH) ≫ (((sY) * (sY)) • (Mul₀Y))

open scoped Notation.R₀H

set_option hygiene false in
local notation "τR" => realNatAt Y N R' X E hK hO (SXH) (hS'a) (AH) (AH)

set_option hygiene false in
local notation "eHW" => congrArg (RecordDatum.WordCat.mk (laws := RLaws))
  (cellWord_tensor Y N R' X E (HostY).obj (HostY).obj)

set_option hygiene false in
local notation "eHT" => congrArg (RecordDatum.WordCat.mk (laws := RLaws)) (cellWord_tensor Y N R' X E (HostY).obj (wT))

set_option hygiene false in
local notation "eTF" => congrArg (RecordDatum.WordCat.mk (laws := RLaws)) (cellWord_tensor Y N R' X E (wT) (wF))

set_option hygiene false in
local notation "tq" => X.ι (chartScale_sq_field Y).choose

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- The square of a number whose inverse is the value of a nonzero element of a field is such a value. -/
theorem sq_field_of_inv_field {K : Type*} [Field K] (f : K →+* ℂ) {a : ℂ} (h : ∃ t : K, t ≠ 0 ∧ f t = a⁻¹) :
    ∃ t : K, t ≠ 0 ∧ f t = a * a := by
  obtain ⟨t, ht, hte⟩ := h
  exact ⟨t⁻¹ * t⁻¹, mul_ne_zero (inv_ne_zero ht) (inv_ne_zero ht), by rw [map_mul, map_inv₀, hte, inv_inv]⟩

include Y in
/-- **The square of the scale of the chart unit is the value of a nonzero element of the field.** -/
theorem chartScale_sq_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = (sY) * (sY) :=
  sq_field_of_inv_field _ (chartScale_inv_field Y)

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom)

variable (hcup : cupWire Y ∈ (EActY).actual)

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
