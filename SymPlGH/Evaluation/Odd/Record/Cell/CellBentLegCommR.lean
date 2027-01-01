module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActChartR
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right leg law at the vacua of the host of the cell from its inputs (Lemma 15.17)

Lemma 15.17.

The mirror of `RNatCell.CellBentInputs.wholeTurnedR_legComm`. At the host of the cell built from its inputs
(`RNatCell.CellBentInputs`), the projection of every vacuum is the slot twist of the realized projection of the uncut
host and its block data are bimodule maps. When the passages through `dᵛ` and the charts of the blocks at every vacuum
are the slot twists of the realized passages and charts (as at the cell's own codes, where these hold by definition),
and the passages and charts of the blocks are natural, the whole turned left action on `dᵛ` at every vacuum commutes
with the twisted realized left leg of every chart whose left leg crosses the blocks
(`RNatCell.CellBentInputs.wholeTurnedL_legComm`, the right leg law at the vacuum). For an action of the comparison
codes by legs the chart, its leg laws and the naturality of both legs come from the legs
(`RNatCell.CellBentInputs.wholeTurnedL_legComm_ofLegs`).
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
open SymPlGH.Even.Record (pointReaders)

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3 Notation.Cfc Notation.dW_2
  Notation.HB Notation.KW Notation.Ob_2

/-- **The right leg law at the vacua of the host of the cell from its inputs** (Lemma 15.17):
when the passages through `dᵛ` and the charts of the blocks at every vacuum are the slot twists of the realized
passages and charts, the passages and charts of the blocks are natural and the realized projection of the second block
word is a bimodule map, the whole turned left action on `dᵛ` at every vacuum commutes with the twisted realized left
leg of a chart whose left leg crosses the blocks, the left leg natural for the passages of the extra words. -/
theorem CellBentInputs.wholeTurnedL_legComm {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO)
    (hpDv : ∀ v b, I.data.bp.passDv v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassDv₀ Y N R' X E hK hO b))
    (hc : ∀ v b, I.data.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))
    (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E)
    (hef : (X.adjoinWireDatum E false).OBimod (X.adjoinWireDatum_laws E false) (cellBlockE Y N R' X E hK hO false))
    (v : I.data.cw.vacua.V) (ξ : X.L.K)
    (hH : I.data.cw.vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocksL χ)
    (hχ : χ.hom ∈ (EActY).actual) (hNl : CellNatural Y N R' X E (Y.cellLegLW χ)) :
    (α_ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩ (I.data.cw.vacua.rH v)).hom ≫
        ((⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ◁ I.data.cw.vacua.wholeTurnedL I.data.bp ξ v hH) ≫
          RecordDatum.wordRd (lawsb)
            (legLWO Y N R' X E hK hO ((Ob).shift v) χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) =
      (RecordDatum.wordRd (lawsb)
          (legLWO Y N R' X E hK hO ((Ob).shift v) χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) ▷
            I.data.cw.vacua.rH v) ≫
        I.data.cw.vacua.wholeTurnedL I.data.bp ξ v hH :=
  wholeTurnedL_legComm_legLWO Y N R' X E hK hO (X.adjoinWireDatum_pivotalBends' E false) I.data.cw.vacua I.data.bp
    I.data.hbp ((Ob).shift v) v ξ hH (fun b => hpDv v b) (fun b => hc v b)
    (obimod_cellBlockPass Y N R' X E hK hO true false (hNB true false))
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true)) hef (CellWordCode.he (KW)) rfl HEq.rfl
    χ hχc hχ hNl

end RNatCell

end Bent

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Np : (openedNewCodes Dt L).Placement} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.NO Notation.AlphY Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3
  Notation.Cfc_dW_etc Notation.HB Notation.KW

end RNatCell

end Legs

end SymPlGH.Evaluation.Odd.Record

