module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActChart
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# L2 at the vacua of the host of the cell from its inputs (Lemma 15.17)

Lemma 15.17.

At the host of the cell built from its inputs (`RNatCell.CellBentInputs`), the projection of every vacuum is the slot
twist of the realized projection of the uncut host, and its block data are bimodule maps. When the passages and charts
of the blocks at every vacuum are the slot twists of the realized passages and charts (as at the cell's own codes,
where these hold by definition), the whole turned right action on `d` at every vacuum commutes with the twisted
realized right leg of every chart whose legs cross the blocks and are natural for the strands
(`RNatCell.CellBentInputs.wholeTurnedR_legComm`, L2 at the vacuum).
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

/-- **L2 at the vacua of the host of the cell from its inputs** (Lemma 15.17): when the
passages and charts of the blocks at every vacuum are the slot twists of the realized passages and charts, the whole
turned right action on `d` at every vacuum commutes with the twisted realized right leg of a chart whose legs cross
the blocks and are natural for the strands, the right leg natural for the passages of the extra words. -/
theorem CellBentInputs.wholeTurnedR_legComm {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO)
    (hpD : ∀ v b, I.data.bp.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassD₀ Y N R' X E hK hO b))
    (hc : ∀ v b, I.data.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))
    (v : I.data.cw.vacua.V) (ξ : X.L.K)
    (hH : I.data.cw.vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocks χ)
    (hχn : Y.LegsNatural χ) (hχ : χ.hom ∈ (EActY).actual) (hNr : CellNatural Y N R' X E (Y.cellLegRW χ)) :
    (α_ (I.data.cw.vacua.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y N R' X E H⟩).inv ≫
        (I.data.cw.vacua.wholeTurnedR I.data.bp ξ v hH ▷ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb)
            (legRWO Y N R' X E hK hO ((Ob).shift v) χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl) =
      (I.data.cw.vacua.rH v ◁ RecordDatum.wordRd (lawsb)
          (legRWO Y N R' X E hK hO ((Ob).shift v) χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl)) ≫
        I.data.cw.vacua.wholeTurnedR I.data.bp ξ v hH :=
  wholeTurnedR_legComm_legRWO Y N R' X E hK hO (X.adjoinWireDatum_pivotalBends' E false) I.data.cw.vacua I.data.bp
    I.data.hbp ((Ob).shift v) v ξ hH (fun b => hpD v b) (fun b => hc v b) (CellWordCode.he (KW)) rfl HEq.rfl χ hχc hχn
    hχ hNr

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

