module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyColumnChart
public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Evaluation.Odd.Record.ColumnChartTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# `hUA` of the cell from the charts of the columns of the cut copy (Lemma 15.17)

Lemma 15.17 (at the common reference the diagonal is read by
`κ(j_i ⊗ x) = x p_i`, the insertions agreeing by balance over `R`).

`RNatCell.cellBent_hUA_of_columnCharts`: at a record frame, **the cut unit of the host of the cell acts on the range of
`A` as `ξ N_γ ⊗ A`**: the turned action beside the cut unit is the action of the element of the middle pair of
`cellBent_turnedCut_element_realized`, which is the reading of `Φ ∘ (cut unit)` for the opened chart `Φ` of the two
blocks through the realized cross (`RecordDatum.wordRd_twoBlockChart`); with the cut unit in the rmul form, the columns
charting to the coevaluation followed by right multiplications and the move of the resulting right multiplication on
the range of `A`, `RecordDatum.RecordVacua.hUA_turnedSideR_of_columnCharts` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

open scoped Kronecker

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.BB Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY
  Notation.cw Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw

set_option hygiene false in

/-- **The column chart law at a position from the law at the base** (Section 15): the charts of the blocks
and the cross of the vacuum `v` are the slot twists by the permutation of `v` of the realized charts and cross, so a
law `Φ₀ ∘ C₀ = cup ∘ r(Γ₀)` for the opened chart `Φ₀` at the base gives the law for the twisted columns at `v`, with
`Γ₀` moved by the slot action, for a cup fixed by the slot twists. -/
theorem cellBent_hcol_of_base (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {cup : (Rb).OMap [] [(Rb).dual dW, dW]} (hcupO : (Rb).OBimod (lawsb) cup)
    (hcupT : RecordDatum.otwist (lawsb) ((Ob).shift v) cup = cup)
    {κ' : Type} (C₀ : κ' → (Rb).OMap [] ((CuI).vacua.host v)) (Γ₀ : κ' → (Rb).Reg → X.L.K)
    (h0 : ∀ h', RecordDatum.ocomp (lawsb)
        (RecordDatum.ocast (Rb) hH.symm rfl (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
          (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false)
            (cellChartRec Y N R' X (Eb) hK hO true)) (cellCross Y N R' X (Eb) hK hO true false)))) (C₀ h') =
        RecordDatum.ocomp (lawsb) cup (RecordDatum.rmulO (lawsb) (Γ₀ h'))) (h' : κ') :
    RecordDatum.ocomp (lawsb)
        (RecordDatum.ocast (Rb) hH.symm rfl (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
          (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BB).chart v false) ((BB).chart v true))
            ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))))
        (RecordDatum.otwist (lawsb) ((Ob).shift v) (C₀ h')) =
      RecordDatum.ocomp (lawsb) cup (RecordDatum.rmulO (lawsb) ((Rb).slotAction ((Ob).shift v) *ᵥ Γ₀ h')) :=
  RecordDatum.columnChart_twoBlock_otwist ((Ob).shift v) dW (BB).hdd hH.symm
    (cellCross Y N R' X (Eb) hK hO true false) (cellChartRec Y N R' X (Eb) hK hO true)
    (cellChartRec Y N R' X (Eb) hK hO false) (C₀ h') hcupO.1 hcupT (Γ₀ h') (h0 h')

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
