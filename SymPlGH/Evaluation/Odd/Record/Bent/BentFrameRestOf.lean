module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiring
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Evaluation.Odd.Record.EntryBentHostParts
public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostMaps
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutSupport
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActPRefined
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedRefinedFrame
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The facts of the frame parts and the inputs of the projection rule at the cell's own codes from their parts

Lemmas 15.16, 15.17, 15.19 and 15.24.

The facts of the frame parts still to be given at the cell's own codes (`RNatBentFrameRest`) split into four parts:
* the copy cut data of the copies of the centre at the uncut host (`RNatBentCopyCuts`); the supports then cut the copy
  cuts, since the realized product is an opened bimodule map (`RNatCell.CellBentRest.of_copyCuts`);
* the positions of the points of the comparison codes at every atom and live piece, with the supports of the two
  positions and the diagonal action of the cut units of the blocks (`RNatBentPiecePositions`), which give the types of
  the selected pieces (`RNatCell.CellBentData.pieceTypes_of_positions`, from `pieceType_of_positions`);
* the laws of the turned pair actions of the host of the type of each live piece with the cut reader carried to the
  pair, after the cut by the incidence of the corner type (`RNatBentTurnedLaws`); they give the positions and carriers
  at every corner (`RNatCell.BentCellPremises.cornerParts_of_turnedLaws`).

The inputs of the projection rule (`RNatBentRuleInputs`) split into the right linearity of the realized strand
identity and of its record cables at the codes of the cell bridged at every sort (`RNatBentStrandLinear`, which holds:
`rnatBentStrandLinear`, the sub-codes keeping the bridged realizations of their full codes), (C2) at the single-lift
cables (`RNatBentC2`) and the rule of the single-lift cables (`RNatBentPinRule`); at the sub-codes the pairs are
adjoined only at the bundle sorts, so the rule of the copies (`RNatBentPinCopy`) gives it only through that route.
The bridges of the realizations at every sort come from the bridges of the grade code and of the code of the centre
and the bridged comparison codes (`RNatCell.cellSorts_codeBridge`).

So these parts and the double crossing of the uncut host (`RNatHostLiftCore`) give the data of the host of the cell at
every record frame (`rnatBentCellData_of_parts`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

without_info_trees
open scoped Notation.NC

without_info_trees
open scoped Notation.NpC

without_info_trees
open scoped Notation.EbC

without_info_trees
open scoped Notation.hδC_2

without_info_trees
open scoped Notation.hcC

without_info_trees
open scoped Notation.lawsC

without_info_trees
open scoped Notation.WFPC

without_info_trees
open scoped Notation.KWC

without_info_trees
open scoped Notation.hFC

without_info_trees
set_option hygiene false in
set_option quotPrecheck false in
local notation "rdC" => ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg

without_info_trees
set_option hygiene false in
set_option quotPrecheck false in
local notation "PremC" => (BIC).data.premises (rdC) (hδC) hsupp
  ((BIC).data.readers (rdC) (hδC) hsupp hw) ((BIC).data.physVacua (rdC) (hδC) hav hsupp hc₀)
  ((BIC).data_dB ▸ hcC)

without_info_trees
open scoped RNatCell.Notation.ExtCY_2

without_info_trees
open scoped RNatCell.Notation.EActY

without_info_trees
open scoped RNatCell.Notation.LiftsY_2

without_info_trees
open scoped RNatCell.Notation.URealY_2

without_info_trees
open scoped RNatCell.Notation.FixY_2

without_info_trees
open scoped RNatCell.Notation.HutY_2

without_info_trees
open scoped RNatCell.Notation.StrandY_2

without_info_trees
open scoped RNatCell.Notation.scR

without_info_trees
open scoped RNatCell.Notation.LcR

without_info_trees
open scoped RNatCell.Notation.NR

without_info_trees
open scoped RNatCell.Notation.NpR

without_info_trees
open scoped RNatCell.Notation.EbR

/-! ### Positions of the pieces and the laws at the corners, at the bend datum -/

section Pieces

open RecordDatum RecordDatum.WholeLifts

without_info_trees
variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

without_info_trees
open scoped Notation.Eb

without_info_trees
open scoped Notation.Ib

without_info_trees
open scoped Notation.Wb

without_info_trees
open scoped Notation.hWb

without_info_trees
open scoped Notation.Rb

without_info_trees
open scoped Notation.lawsb

without_info_trees
open scoped Notation.wW

without_info_trees
open scoped Notation.dW

without_info_trees
open scoped Notation.HW

without_info_trees
open scoped Notation.baseW

without_info_trees
open scoped Notation.rdW

without_info_trees
open scoped Notation.PckU

without_info_trees
open scoped Notation.AtC_2

without_info_trees
variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open Classical in
include Np in
/-- **Positions of the points at the selected pieces** (Lemma 15.17): a
whole type at every atom and every piece, whose position pair has supports above the atom and whose vacuum lies above
the atom, at a live piece, with the cut unit of each block acting on the selected piece through the turned pair
actions as the identity at the position of the piece and as zero at the others. -/
def PiecePositions (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW]) : Prop :=
  let _ : N.Placement := Np
  ∃ jPos : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.WT,
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.z (jPos c₀ a).1 (jPos c₀ a).2.2.2) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.s (jPos c₀ a).1 (jPos c₀ a).2.1) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.s (jPos c₀ a).1 (jPos c₀ a).2.2.1) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ k : Cw.vacua.ι (jPos c₀ a).1,
      PckU ≫ (λ_ _).inv ≫ ((Cw.vacua.rU (jPos c₀ a).1 ≫ Cw.vacua.rQ (jPos c₀ a).1 k) ▷ _) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ (jPos c₀ a).1 k hH
          (Fl.side dW (base := baseW) a)) =
      if k = (jPos c₀ a).2.1 then PckU else 0) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ k : Cw.vacua.ι (jPos c₀ a).1,
      PckU ≫ (ρ_ _).inv ≫ (_ ◁ (Cw.vacua.rU (jPos c₀ a).1 ≫ Cw.vacua.rQ (jPos c₀ a).1 k)) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ (jPos c₀ a).1 k hH
          (Fl.side dW (base := baseW) a)) =
      if k = (jPos c₀ a).2.2.1 then PckU else 0)

without_info_trees

open Classical in
include Np in
/-- **Positions of the points at the selected pieces, at given vacua** (Lemma 15.17): the positions
of the points (`PiecePositions`) with the vacuum of the type of each piece the given one. -/
def PiecePositionsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) : Prop :=
  let _ : N.Placement := Np
  ∃ jPos : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.WT,
    (∀ c₀ a, (jPos c₀ a).1 = vsel c₀ a) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.z (jPos c₀ a).1 (jPos c₀ a).2.2.2) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.s (jPos c₀ a).1 (jPos c₀ a).2.1) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (Cw.vacua.s (jPos c₀ a).1 (jPos c₀ a).2.2.1) = c₀) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ k : Cw.vacua.ι (jPos c₀ a).1,
      PckU ≫ (λ_ _).inv ≫ ((Cw.vacua.rU (jPos c₀ a).1 ≫ Cw.vacua.rQ (jPos c₀ a).1 k) ▷ _) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ (jPos c₀ a).1 k hH
          (Fl.side dW (base := baseW) a)) =
      if k = (jPos c₀ a).2.1 then PckU else 0) ∧
    (∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ k : Cw.vacua.ι (jPos c₀ a).1,
      PckU ≫ (ρ_ _).inv ≫ (_ ◁ (Cw.vacua.rU (jPos c₀ a).1 ≫ Cw.vacua.rQ (jPos c₀ a).1 k)) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ (jPos c₀ a).1 k hH
          (Fl.side dW (base := baseW) a)) =
      if k = (jPos c₀ a).2.2.1 then PckU else 0)
open Classical in
include Np in
set_option maxHeartbeats 1000000 in
/-- **A type at the given vacuum of every selected piece from the positions of the points** (Lemma 15.17). -/
theorem pieceTypes_of_piecePositionsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hH : Cw.host = HW) (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (h : PiecePositionsAt Np R' X E Cw hC Fl hH bp ξ hfl vsel) :
    ∀ {c₀ : (Rb).Reg → (Ib).L.K}, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      ∃ t : Cw.vacua.WT, t.1 = vsel c₀ a ∧ (Rb).prod c₀ (Cw.vacua.wholeLifts.inc t) = c₀ ∧
        PieceUnitLaws Np R' X E Cw Fl hH bp ξ hfl c₀ a t := by
  obtain ⟨jPos, hv, hz, hsL, hsR, hdiagL, hdiagR⟩ := h
  intro c₀ hc a ha
  refine ⟨jPos c₀ a, hv c₀ a, ?_, ?_, ?_⟩
  · rw [RecordDatum.RecordVacua.wholeLifts_inc, ← (Rb).prod_assoc (lawsb), hz c₀ hc a ha,
      ← (Rb).prod_assoc (lawsb), hsL c₀ hc a ha, hsR c₀ hc a ha]
  · have h := hdiagL c₀ hc a ha (jPos c₀ a).2.1
    rwa [ite_eq_left_of_eq_true _ _ (eq_self _)] at h
  · have h := hdiagR c₀ hc a ha (jPos c₀ a).2.2.1
    rwa [ite_eq_left_of_eq_true _ _ (eq_self _)] at h

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The data of the host of the cell -/

section HostData

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

without_info_trees
open scoped Notation.Eb

without_info_trees
open scoped Notation.Rb_4

without_info_trees
open scoped Notation.lawsb_5

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.KW

without_info_trees
open scoped Notation.PW

without_info_trees
open scoped Notation.eH_2

without_info_trees
open scoped Notation.mH_3

without_info_trees
open scoped Notation.uH_2

without_info_trees
open scoped Notation.UL₀

without_info_trees
open scoped Notation.X₀_2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "c₀b" => RNatCell.bentCentreCopy0 Y R' X (Eb) hK hO hF

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "rH" => (X.adjoinWireDatum (Eb) false).conj
  (X.ι (KW).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀b" => RNatCell.bentCentreSupp0 Y R' X (Eb) hK hO hF (rH)

without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)

without_info_trees
include Np in
set_option maxHeartbeats 1000000 in
/-- **The copy cut data of the copies of the centre at the uncut host** (Section 15): at
the code of the centre of the cell on the sort `zs`, for the copies of the centre with entries in the field of the
record, with their supports scaled to the unit of the uncut host and the block dimension of the host. -/
def CellBentCopyCuts (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι) (zs : N.τ)
    (hZ : N.G.code zs = (zWordCode Y).codeR) (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) : Prop :=
  let _ : N.Placement := Np
  ∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) (hostDB Y) ((c₀b) i) ((s₀b) i)

without_info_trees
variable {Y Np R' X E}

without_info_trees
include Np in
set_option maxHeartbeats 1000000 in
/-- **The facts of the copies of the centre from their copy cut data** (Lemma 15.17): each support is central and cuts
its copy, and the realized product of the uncut host is an opened bimodule map, so the support cuts the copy cut
(`RecordDatum.ocut_copyCutO_of_cut`). -/
theorem CellBentRest.of_copyCuts {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι} {zs : N.τ}
    {hZ : N.G.code zs = (zWordCode Y).codeR} {hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X}
    (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
    (hcd : CellBentCopyCuts Y Np R' X E hK hO zs hZ hF) : CellBentRest Y Np R' X E hK hO zs hZ hF where
  hcd := hcd
  hQs i := by
    have hm : (Rb).OBimod (lawsb) (mH) := obimod_cellHostMul Y N R' X (Eb) hK hO (KW) hNm
    exact RecordDatum.ocut_copyCutO_of_cut (lawsb) (hcd i).s_central hm (hcd i).c_cut
without_info_trees
include Np in
set_option maxHeartbeats 1000000 in
/-- **Positions of the points at the selected pieces of the host of the cell, at the vacua of the pieces**
(`PiecePositionsAt`). -/
def CellBentData.PiecePositions (I : CellBentData Y Np R' X E) : Prop :=
  PiecePositionsAt Np R' X E I.cw I.laws I.fl I.hH I.bp I.ξ
    (fun _ => X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb _)) I.vsel

without_info_trees
include Np in
set_option maxHeartbeats 4000000 in
/-- **The types of the selected pieces of the host of the cell from the positions of the points** (Lemma 15.17). -/
theorem CellBentData.pieceTypes_of_positions (I : CellBentData Y Np R' X E) (h : I.PiecePositions) :
    I.PieceTypes := by
  intro c₀ hc hζ a ha
  have hc' : ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).IsReadingAtom c₀ := by
    kernel_exact RecordDatum.LetterAlgebra.IsReadingAtom.mk hc hζ
  have ha' : RecordDatum.ocut ((X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws).datum.adjoinWire
      (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
        (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false))) c₀ (I.rdW a) ≠ 0 := by
    kernel_exact ha
  kernel_exact pieceTypes_of_piecePositionsAt Np R' X E I.cw I.laws I.fl I.hH I.bp I.ξ
    (fun a => X.wireFl_of_not_wire R' (Eb) (RecordDatum.wemb ((X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL
      (Eb).readerLaws).datum.smBase a)) (RecordDatum.not_wire_wemb ((X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL
        (Eb).readerLaws).datum.smBase a))) I.vsel h hc' a ha'

end RNatCell

end HostData

/-! ### The bridges of the realizations at the sorts -/

section Bridges

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

without_info_trees
variable (Y : RNatCell S C finite)

without_info_trees
set_option maxHeartbeats 1000000 in
/-- **The bridges of the realizations of the codes of the cell at every sort** (Lemma 15.17): the grade code and the
code of the centre by their bridges (`gradeSortBridge`, `centreSortBridge`), the comparison codes bridged. -/
theorem cellSorts_codeBridge (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : CentreLetterData Y)
    (comp : Fin 2 → CellSortCode Y) (hper : 2 < period) (hB : ∀ j, Y.SortBridged (comp j) hper) :
    ∀ t, CodeBridge Y (Y.cellSorts Hg Hz comp) hper t
  | .grade => realizedBridge_of_sortBridge Y (Y.gradeSortBridge Hg) hper
  | .centre => realizedBridge_of_sortBridge Y (Y.centreSortBridge Hz) hper
  | .comp j => hB j

end RNatCell

end Bridges

/-! ### The facts of the frame parts and the inputs of the projection rule -/
/-- **The copy cut data of the copies of the centre at the cell's own codes** (Section 15): in the
setting of `RNatBentFrameRest`, the copies of the centre with their supports have copy cut data
at the uncut host with the block dimension of the host. -/
def RNatBentCopyCuts : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (_hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (_hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (_hsupp : X.SupportRecord pair)
    (_hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (_hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (_hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (_hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (_hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell)),
  RNatCell.CellBentCopyCuts cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)

without_info_trees
set_option maxHeartbeats 1000000 in
/-- **The positions of the points at the selected pieces at the cell's own codes** (Lemma 15.17): in
the setting of `RNatBentFrameRest`, for every choice of the facts of the copies of the centre, positions of the points
at the selected pieces of the host of the cell (`RNatCell.CellBentData.PiecePositions`). -/
def RNatBentPiecePositions : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  (BIX).data.PiecePositions

without_info_trees
/-- **The right linearity of the realized strand identity and of its cables at the codes of the cell bridged at
every sort** (Lemmas 15.16 and 15.17): at the codes of the cell at the sorts given at their left letters, the
realizations of the codes at every sort bridged, at every record frame with the readers of the action of `J` over
whose field the frame chain and the residues of the cell are defined, the realized identity of the strand word of the
lift `true` and its record cables are right linear. -/
def RNatBentStrandLinear : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
  (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
  (_hbr : ∀ t, RNatCell.CodeBridge Y (scR) hper t)
  (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
  {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
    (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
  (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
  (HL : H.Legs) (LR : H.LegReads HL)
  (hHA : Y.HeadsAtOpened rfl R' X
    (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
  (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
    (Y.hostDB : X.L.K))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
  (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
      (RNatCell.realNat Y (NR) R' X (EbR) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)) ∧
    (∀ l, (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
      (RNatCell.liftCable Y (NR) R' X (EbR) hK hO true l))

without_info_trees
/-- **(C2) at the single-lift cables at the cell's own codes** (Lemma 15.16): in the setting of
`RNatBentRuleInputs`. -/
def RNatBentC2 : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
  (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
  (_hB : ∀ j, Y.SortBridged (comp j) hper) (_hJ : Y.CutComp comp)
  (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
  {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
    (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
  (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
  (HL : H.Legs) (LR : H.LegReads HL)
  (hHA : Y.HeadsAtOpened rfl R' X
    (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
  (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
    (Y.hostDB : X.L.K))
  (_hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
  (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
  (_hO : MatOverL X.L Y.O.res.ι)
  (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
  ∀ x, RNatCell.CellC2SL Y (NR) R' X (EbR) (fun t => (scR t).U) (Y.ownCoordsD hper Hg Hz comp kc Dd)
    (fun t => (cellCodes Y (LcR) t).emb) x
without_info_trees
set_option maxHeartbeats 1000000 in
/-- **The rule of the single-lift cables at the cell's own codes** (Section 15): in the setting of
`RNatBentRuleInputs`, at coordinates ranking the comparison codes positively (so that the new codes of rank `0` are
the bundle codes); at the sub-codes the pairs are adjoined only at the bundle sorts, so the rule of the single-lift
cable is given itself, not through the relations of the pairs at every sort. -/
def RNatBentPinRule : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
  (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
  (_hB : ∀ j, Y.SortBridged (comp j) hper) (_hJ : Y.CutComp comp)
  (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
  {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
    (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
  (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
  (HL : H.Legs) (LR : H.LegReads HL)
  (hHA : Y.HeadsAtOpened rfl R' X
    (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
  (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
    (Y.hostDB : X.L.K))
  (_hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
  (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
  (_hO : MatOverL X.L Y.O.res.ι)
  (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
  ∀ x l, RNatCell.CellPinRule Y (NR) R' (NpR) Y.xfer Y.roots Y.conj Y.keep X (EbR) (fun t => (scR t).U)
    (Y.ownCoordsD hper Hg Hz comp kc Dd) (fun t => (cellCodes Y (LcR) t).emb) x l

without_info_trees
set_option maxHeartbeats 1000000 in
/-- **The right linearity of the strand identity and of its cables at the codes of the cell**
(Lemmas 15.16 and 15.17): the sub-codes keep the bridged realizations of their full codes, so the
strand identity and the
strand cables are natural for the passages of the extra words (`RNatCell.olin_realNat_strandId_diag`,
`RNatCell.olin_liftCable_strand_diag`). -/
theorem rnatBentStrandLinear :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
    (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
    (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
    (_hbr : ∀ t, RNatCell.CodeBridge Y (scR) hper t)
    (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
    {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
      (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : Y.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (Y.hostDB : X.L.K))
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
    (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
        (RNatCell.realNat Y (NR) R' X (EbR) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)) ∧
      (∀ l, (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
        (RNatCell.liftCable Y (NR) R' X (EbR) hK hO true l)) := by
  intro q P Rp D s C hs finite roots pair _ _ S Y hper Hg Hz comp kc Dd hbr L J Cd k' R' X hmem H HL LR hHA hcnt hK hO
    hR hE
  have hbr' : ∀ t, RNatCell.RealizedBridge Y (Y.sortRealized ((scR) t) hper) := by
    kernel_exact hbr
  exact ⟨RNatCell.olin_realNat_strandId_diag Y hper (scR) kc Dd L R' X (EbR) hbr' hK hO true,
    fun l => RNatCell.olin_liftCable_strand_diag Y hper (scR) kc Dd L R' X (EbR) hbr' hK hO true l⟩

without_info_trees
/-- **The inputs of the projection rule at the cell's own codes from their parts**
(Lemmas 15.16 and 15.17): the right linearity of the strand identity and its cables
(`rnatBentStrandLinear`) at the codes bridged at
every sort by the bridges of the realizations at the sorts (`RNatCell.cellSorts_codeBridge`), (C2) at the single-lift
cables and the rule of the single-lift cables. -/
theorem rnatBentRuleInputs_of_parts (hC2 : RNatBentC2) (hpin : RNatBentPinRule) : RNatBentRuleInputs := by
  intro q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L J Cd k' R' X hmem H HL LR hHA hcnt
    hrank hK hO hR hE
  have hSL := kapp% (@rnatBentStrandLinear) q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd
    (RNatCell.cellSorts_codeBridge Y Hg Hz comp hper hB) L (@J) Cd k' R' X hmem H HL LR hHA hcnt hK hO hR hE
  have hC := kapp% (@hC2) q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L (@J) Cd k' R' X
    hmem H HL LR hHA hcnt hrank hK hO hR hE
  have hP := kapp% (@hpin) q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L (@J) Cd k' R'
    X hmem H HL LR hHA hcnt hrank hK hO hR hE
  kernel_exact And.intro hSL.1 (And.intro hSL.2 (And.intro hC hP))

end SymPlGH.Evaluation.Odd.Record
