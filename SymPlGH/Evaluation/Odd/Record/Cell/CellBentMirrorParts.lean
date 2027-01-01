module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnBlockMirrorSame
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCapRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistHbase
public import SymPlGH.Evaluation.Odd.Record.MatesCommTwisted
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted mirror of the whole turned actions of the host of the cell from its parts
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

For the data of the host of the cell whose passages and charts of the blocks at each vacuum are the slot twists of the
realized ones, at the position of the vacuum in the bent slot orbit, and whose projection of each vacuum is the slot
twist of the realized projection of the uncut host: when the bends of the realized passages agree, the realized
vacuum projections are their own mates and the realized forms are the nested caps cut by them, each turned block
action is its own mirror (`RNatCell.CellBentData.turnBlockMirrorSame_of_parts`), the projection of every vacuum is
twisted-mirrored by the slot twist of the realized native twist (`RNatCell.cellTwist_mateAdjoint_rE_heq`), and with
the twist carrying the turned left action with the blocks exchanged to the turned left action, the whole turned
actions are twisted mirrors (`RNatCell.CellBentData.wholeLetterMirrorT_of_parts`); the adjoint of the twist followed
by the twist is absorbed by every projection (`RNatCell.CellBentData.twist_adj_comp_rE`).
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

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.cw Notation.snk

set_option hygiene false in
local notation "snb" => snake_bend N R' X E (X.adjoinWireDatum_snake R' E)

open scoped Notation.Ob_2 Notation.DW_EW_etc Notation.O₂n_PBn

set_option hygiene false in
set_option quotPrecheck false in
local notation "O₁b" => RecordDatum.OPairing.ofLetter (lawsb) (snb) (cw true)

set_option hygiene false in
set_option quotPrecheck false in
local notation "O₂b" => RecordDatum.OPairing.dualLetter (lawsb) (snb) (cw true) rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "H8" => [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true),
  cw true, (Rb).dual (cw true)]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}
  {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option maxHeartbeats 1000000 in
/-- **Each turned block action of the host of the cell is its own mirror at every vacuum** (Lemmas 15.16 and 15.17), for
block data whose passages and charts at each vacuum are the slot twists of the realized ones at the position of the
vacuum in the bent slot orbit. -/
theorem CellBentData.turnBlockMirrorSame_of_parts (I : CellBentData Y Np R' X E)
    (hNB : ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (hNe : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hEt : ∀ b, CellVacSelfMate Y N R' X E I.hK I.hO (snk) b) (hcX : ∀ b, CellVacFormCap Y N R' X E I.hK I.hO (snk) b)
    (hG : ∀ b, ((RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ DW ⟶ DW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E I.hK I.hO b true)) ▷ (EW ⊗ BW)) ≫
        (𝟙 _ ⊗≫ BW ◁ ((O₂n).P.evaluation' ▷ BW) ⊗≫ (PBn).P.evaluation') =
      ((DW ⊗ BW) ◁ (RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ EW ⟶ EW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E I.hK I.hO b false))) ≫
        (𝟙 _ ⊗≫ DW ◁ ((PBn).P.evaluation' ▷ EW) ⊗≫ (O₂n).P.evaluation'))
    (B : I.cw.vacua.BlockLetterActs (cw true)) (hB : B.Obimod) (ι : I.cw.vacua.V → (Ob).V)
    (hpD : ∀ v b, B.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift (ι v)) (cellPassD₀ Y N R' X E I.hK I.hO b))
    (hpDv : ∀ v b, B.passDv v b =
      RecordDatum.otwist (lawsb) ((Ob).shift (ι v)) (cellPassDv₀ Y N R' X E I.hK I.hO b))
    (hpC : ∀ v b, B.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift (ι v)) (cellChartRec Y N R' X E I.hK I.hO b))
    (v : I.cw.vacua.V) :
    I.cw.vacua.TurnBlockMirrorSame B (O₁b).P (O₂b).P v := by
  have hp : (Rb).PivotalBends' := by kernel_exact X.adjoinWireDatum_pivotalBends' E false
  have hε₂ := RecordDatum.OPairing.dualLetter_evaluation (lawsb) (snb) (cw true) rfl B.hdd
  have hη₁ := RecordDatum.OPairing.ofLetter_coevaluation_adjoint (lawsb) hp (snb) (cw true) rfl
  refine RecordDatum.RecordVacua.turnBlockMirrorSame_of_parts hB (O₁b).P (O₂b).P v hε₂ hη₁ (fun b => ?_)
    (fun b => ?_)
  · exact cellPassMirror_vacua Y N R' X E I.hK I.hO (snk) hNB hG B (fun w => (Ob).shift (ι w)) hpD hpDv v b
  · rw [hpC v b]
    exact cellChart_hchart_of_vac Y N R' X E I.hK I.hO (X.adjoinWireDatum_pivotalBends' E false) (cupWire_actual Y)
      (snk) b (hNC b) (hNe b) (hEt b) (hcX b) (ι v)

set_option maxHeartbeats 1000000 in
/-- **The whole turned actions of the host of the cell are twisted mirrors at every vacuum**
(Lemmas 15.16 and 15.17): for
the slot twist `Θ v` of the realized native twist, when each turned block action is its own mirror, the projection of
the vacuum is the slot twist of the realized projection of the uncut host, the scale of the turned actions is real and
`Θ v` carries the turned left action with the blocks exchanged to the turned left action. -/
theorem CellBentData.wholeLetterMirrorT_of_parts (I : CellBentData Y Np R' X E)
    (hNe : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hNκ : CellNatural Y N R' X E (cellTwistMap Y))
    (hEt : ∀ b, CellVacSelfMate Y N R' X E I.hK I.hO (snk) b)
    (B : I.cw.vacua.BlockLetterActs (cw true)) (hB : B.Obimod) (ι : I.cw.vacua.V → (Ob).V)
    (hξ : Star.star (X.L.complexEmbedding I.ξ) = X.L.complexEmbedding I.ξ) (v : I.cw.vacua.V)
    (hH : I.cw.vacua.host v = H8)
    (he : HEq (I.cw.vacua.e v) ((Ob).mapAt (lawsb) (cellHostE Y N R' X E I.hK I.hO (wholeHostCode Y)) (ι v)))
    (Θ : (Rb).OMap (I.cw.vacua.host v) (I.cw.vacua.host v))
    (hΘ : HEq Θ (cellTwistTheta Y N R' X E I.hK I.hO (Ob) (ι v)))
    (hT : I.cw.vacua.TurnBlockMirrorSame B (O₁b).P (O₂b).P v)
    (hθ : (RecordDatum.wordRd (lawsb) (I.cw.vacua.turnedSideRUSwap B v hH) :
        I.cw.vacua.rH v ⊗ (⟨[cw true]⟩ : RecordDatum.WordCat (lawsb)) ⟶ ⟨[cw true]⟩) =
      RecordDatum.wordRd (lawsb) Θ ▷ (⟨[cw true]⟩ : RecordDatum.WordCat (lawsb)) ≫
        (RecordDatum.wordRd (lawsb) (I.cw.vacua.turnedSideRU B v hH) :
          I.cw.vacua.rH v ⊗ (⟨[cw true]⟩ : RecordDatum.WordCat (lawsb)) ⟶ ⟨[cw true]⟩)) :
    I.cw.vacua.WholeLetterMirrorT B I.ξ (O₂b).P v (I.cw.vacua.hostSelfPairing (cw true) (O₁b).P (O₂b).P v hH)
      (RecordDatum.wordRd (lawsb) Θ) hH := by
  have hE := cellTwist_mateAdjoint_rE_heq Y N R' X E I.hK I.hO (snk) hNe hNκ hEt ((Ob).shift (ι v)) v hH he Θ hΘ
  exact RecordDatum.RecordVacua.wholeLetterMirrorT_of_cellParts hB (O₁b).P (O₂b).P v hH (RecordDatum.wordRd (lawsb) Θ)
    hξ hE hT hθ

set_option maxHeartbeats 1000000 in
/-- **The adjoint of the slot twist of the realized native twist followed by it is absorbed by the projection of
every vacuum** (Lemmas 15.16 and 15.17), for the data of the host of the cell whose projection of each vacuum is the
slot twist of the realized projection of the uncut host. -/
theorem CellBentData.twist_adj_comp_rE (I : CellBentData Y Np R' X E) (hNκ : CellNatural Y N R' X E (cellTwistMap Y))
    (hNeW : CellNatural Y N R' X E (CellWordCode.eOf (wholeHostCode Y))) (ι : I.cw.vacua.V → (Ob).V)
    (v : I.cw.vacua.V) (hH : I.cw.vacua.host v = H8)
    (he : HEq (I.cw.vacua.e v) ((Ob).mapAt (lawsb) (cellHostE Y N R' X E I.hK I.hO (wholeHostCode Y)) (ι v)))
    (Θ : (Rb).OMap (I.cw.vacua.host v) (I.cw.vacua.host v))
    (hΘ : HEq Θ (cellTwistTheta Y N R' X E I.hK I.hO (Ob) (ι v))) :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) Θ) ≫ RecordDatum.wordRd (lawsb) Θ ≫
      I.cw.vacua.rE v = I.cw.vacua.rE v := by
  have hu : cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true) = I.cw.vacua.host v :=
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm.trans hH.symm
  have hv : cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) = I.cw.vacua.host v :=
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm.trans hH.symm
  exact cellTwist_adj_comp_rE Y N R' X E I.hK I.hO hNκ hNeW (Ob) (ι v) v hu hv Θ hΘ he

end RNatCell

end SymPlGH.Evaluation.Odd.Record
