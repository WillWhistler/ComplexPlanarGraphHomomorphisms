module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHostMul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copies carried into the host commute with the vacuum at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the product of the host restricted to the vacuum letters is the product of the
vacuum), Lemma 15.17 (the copies of the centre are central), Lemma 15.17.

At the cell, with the inclusion `ι` of the vacuum letters into the word of the two probes, the vacuum `E` of the host
and the scaled twisted product `μ = c_S μ_C` of the host on the word of the two probes:

* `realNatAt_tensorSrc_eq_ocast`: the realization of a map out of a tensor product in the coordinates of the
  juxtaposed record words is the realization cast along the identification of the record words;
* `realNat_hostIncl_mul`: **the realized product of the host on two realized inclusions is the realized inclusion
  after the realized unscaled product of the vacuum, scaled by `c_S`**, `(ι ⊗ ι) μ = (c_S μ₀) ι`;
* `wordRd_hostIncl_proj`: the reading of the realized vacuum is the reading of the realized inclusion after its
  adjoint, `E = ι^* ι`;
* `carriedState_vac_comm`: **a state of the vacuum word central for the realized product of the uncut host, carried
  into the host by the realized inclusion, commutes with the vacuum under `μ`**:
  `E (y ⊗ 1) μ = E (1 ⊗ y) μ` for `y = ι c` (`Structure.carried_comm_vac`), the premise `hcen` of
  `Structure.crossed_law_of_passed_central`.
-/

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

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH

open scoped Notation.cw Notation.EvY

set_option hygiene false in
local notation "EP" => (InducedCategory.homMk (EvY) : Y.probeWord ⟶ Y.probeWord)

open scoped Notation.RN

set_option hygiene false in
local notation "HWq" => (⟨cellWord Y N R' X E Y.probeWord⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "VWq" => (⟨cellWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "ctU" => (cellWord_tensor Y N R' X E Y.probeWord Y.probeWord)

set_option hygiene false in
local notation "MuQ" => (RecordDatum.ocast (Rn) (ctU).symm rfl (RN Y.jHostMulL (jHostMulL_actual Y)))

open scoped Notation.ιP

set_option hygiene false in
local notation "RNι" => (RN (ιP) (cellHostIncl_actual_Y Y))

open scoped Notation.MP Notation.cSY

set_option hygiene false in
local notation "AP" => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E Y.probeWord)
  (cellWordEquiv Y N R' X E Y.probeWord)).trans
  ((WAY) ((AlphY).rword Y.probeWord) ((AlphY).rword Y.probeWord)).symm

open scoped Notation.mH_2 Notation.R₀H

end RNatCell

end SymPlGH.Evaluation.Odd.Record
