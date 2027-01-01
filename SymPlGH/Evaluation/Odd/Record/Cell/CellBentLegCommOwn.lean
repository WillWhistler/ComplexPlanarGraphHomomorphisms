module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The legs of a chart at the cell's own codes are natural, and L2 holds at the vacua (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the cell's own codes the comparison codes are sub-codes of the full codes at their sorts; each keeps the word,
the passages and the cut crossing of its full code (`RNatCell.cellNatural_diag_conjLift`). So the bridges of the full
codes, which the own codes carry (`RNatCell.realizedBridge_cellSorts`), make the legs of a chart carrying its slot
conjugates natural for the passages of the extra words (`RNatCell.cellNatural_cellLegRW_diag`,
`RNatCell.cellNatural_cellLegLW_diag`), and for an action of the comparison codes by legs L2 holds at every vacuum of
the host of the cell (`RNatCell.CellBentInputs.wholeTurnedR_legComm_ofLegs_own`).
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

section Diag

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY

/-- **The realized codes of the cell at the sorts of its own codes are bridged** (Lemma 15.17): the grade code and the
code of the centre by their sort bridges, the comparison codes by the bridges of the own codes. -/
theorem realizedBridge_cellSorts (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CentreLetterData Y) (comp : Fin 2 → CellSortCode Y) (hB : ∀ j, Y.SortBridged (comp j) hper) :
    ∀ t, RealizedBridge Y (Y.sortRealized (Y.cellSorts Hg Hz comp t) hper) := by
  intro t
  rcases t with _ | _ | j
  · kernel_exact realizedBridge_of_sortBridge Y (Y.gradeSortBridge Hg) hper
  · kernel_exact realizedBridge_of_sortBridge Y (Y.centreSortBridge (by kernel_exact Hz)) hper
  · kernel_exact hB j

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

include hbr in
/-- **The naturality at the right leg of a chart moved to `d`, at the codes with the comparison codes on their
sub-codes** (Lemmas 15.16 and 15.17): from the slot conjugates of the chart and the bridges of the full codes. -/
theorem cellNatural_cellLegRW_diag {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    CellNatural Y (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L) R' X E (Y.cellLegRW χ) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellLegRW_actual Y hχ)
    (conjLift_of_conjNat (realizeWire_act' (cellLegRW_actual Y hχ)) (conjNatE_cellLegRW hχE).wire)

include hbr in
/-- **The naturality at the left leg of a chart moved to `dᵛ`, at the codes with the comparison codes on their
sub-codes** (Lemmas 15.16 and 15.17): from the slot conjugates of the chart and the bridges of the full codes. -/
theorem cellNatural_cellLegLW_diag {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    CellNatural Y (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L) R' X E (Y.cellLegLW χ) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellLegLW_actual Y hχ)
    (conjLift_of_conjNat (realizeWire_act' (cellLegLW_actual Y hχ)) (conjNatE_cellLegLW hχE).wire)

end RNatCell

end Diag

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}
  {L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))}
  {Np : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).Placement}
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R'))}
  {E : X.ExtendedReaders}

set_option hygiene false in
local notation "DtO" => cellCodes Y (Y.sortsLeftD hper sc kc Dd)

set_option hygiene false in
local notation "NO" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

open scoped Notation.AlphY Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3

set_option hygiene false in
local notation "Cfc" => FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd Y.O R'

open scoped Notation.dW_2 Notation.HB Notation.KW

set_option hygiene false in
local notation "Ob" => bentCellOrbit Y (NO) R' X E

/-- **L2 at the vacua for the chart of an action of the comparison codes by legs, at the cell's own codes**
(Lemmas 15.16 and 15.17): an action by legs is by an actual chart `χ` whose legs cross the
blocks and are natural for the strands and whose realization carries its slot conjugates; with the bridges of the full
codes its legs are natural for the passages of the extra words, and the whole turned right action on `d` at every
vacuum of the host of the cell commutes with its twisted realized right leg. -/
theorem CellBentInputs.wholeTurnedR_legComm_ofLegs_own {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO)
    (hpD : ∀ v b, I.data.bp.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassD₀ Y (NO) R' X E hK hO b))
    (hc : ∀ v b, I.data.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y (NO) R' X E hK hO b))
    (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))
    {ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (((DtO) (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) ℂ}
    (hL : Y.ActsByLegs L ρ) :
    ∃ (H : Detectors.Alpha.AWords (LObjY)) (χ : H ⟶ cellW Y ⊗ cellWv Y)
      (hw : ∀ j, ((DtO) (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ),
      (∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c) ∧
      ∃ hχ : χ.hom ∈ (EActY).actual, ρ = openedPointAction (DtO) L (fun j x => c • Y.cellLegsAct (DtO) χ hw j x) ∧
        Y.LegsCrossBlocks χ ∧ Y.LegsNatural χ ∧ Y.LegsFixed χ ∧ cellWireWords Y H ∧ Y.LegsCrossBlocksL χ ∧
        ConjNatE (Y := Y) ((AlphY).realize χ.hom) ∧
        CellNatural Y (NO) R' X E (Y.cellLegRW χ) ∧ CellNatural Y (NO) R' X E (Y.cellLegLW χ) ∧
        ∀ (v : I.data.cw.vacua.V) (ξ : X.L.K)
          (hH : I.data.cw.vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]),
          (α_ (I.data.cw.vacua.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y (NO) R' X E H⟩).inv ≫
              (I.data.cw.vacua.wholeTurnedR I.data.bp ξ v hH ▷
                (⟨cellWord Y (NO) R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
                RecordDatum.wordRd (lawsb)
                  (legRWO Y (NO) R' X E hK hO ((Ob).shift v) χ hχ (d := dW) (x := cellWord Y (NO) R' X E H)
                    rfl rfl) =
            (I.data.cw.vacua.rH v ◁ RecordDatum.wordRd (lawsb)
                (legRWO Y (NO) R' X E hK hO ((Ob).shift v) χ hχ (d := dW) (x := cellWord Y (NO) R' X E H)
                  rfl rfl)) ≫
              I.data.cw.vacua.wholeTurnedR I.data.bp ξ v hH := by
  obtain ⟨H, χ, hw, c, hcv, hχ, hρ, hχc, hχn, hfix, hHw, hc_l, hχE⟩ := hL
  have hNr := cellNatural_cellLegRW_diag Y hper sc kc Dd L R' X E hbr hχ hχE
  have hNl := cellNatural_cellLegLW_diag Y hper sc kc Dd L R' X E hbr hχ hχE
  exact ⟨H, χ, hw, c, hcv, hχ, hρ, hχc, hχn, hfix, hHw, hc_l, hχE, hNr, hNl, fun v ξ hH =>
    I.wholeTurnedR_legComm hpD hc v ξ hH χ hχc hχn hχ hNr⟩

end RNatCell

end Legs

end SymPlGH.Evaluation.Odd.Record
