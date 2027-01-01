module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedStrands
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedNaturalOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRecordSquares
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned actions of the host of the cell on the cut unit, with the strand squares realized
(Lemmas 13.27, 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17.

`RNatCell.cellBent_turnedCut_element_realized`: **the turned actions of the host of the cell on the unit cut by a block
are the actions of one element of the middle pair** at a record frame (`cellBent_turnedCut_element`), with the
naturality of the passage of the first block for the chart action of the second, and of the return of the second for
the chart action of the first, supplied at the positions from the realized strand squares (`passD_natural_of_orbit`,
`passDv_return_natural_of_orbit` at `cellPassD_base_natural`, `cellPassDv_base_natural`), and the two crosses equal:
the passage of the strand `true` through the word of `false` is the return of the strand `false` over the word of
`true`, the strands being symmetric (Section 15).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The dual of the wire letter of the fused datum, as a letter of the bent datum.** -/
def bentWireDual : Fin (X.bendWireDatum E false).letters := RecordDatum.wireDual (R := X.fusedDatum E)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab

set_option hygiene false in
local notation "CuIraw" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

with_proofs_inline
set_option maxHeartbeats 3200000 in
/-- **The wire cell of the bent datum at the cell** (Lemmas 13.27, 15.16 and 15.17): the record
vacua of the host of the cell with the copies and supports of the centre at the slots of the bent datum. -/
def bentCuI : RecordDatum.WireCell (lawsb) := CuIraw

open scoped Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw

set_option hygiene false in
local notation "BBraw" => cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest

set_option maxHeartbeats 3200000 in
/-- **The block letter actions of the wire cell of the bent datum at the cell** (Lemma 15.17): the turned block
actions on the dual wire letter, read in the wire cell of the bent datum. -/
def bentBB : (CuI).vacua.BlockLetterActs dW := BBraw

open scoped Notation.BB

/-- A map with a left inverse that has a right inverse equals that right inverse. -/
theorem eq_of_comp_eq_id_of_comp_eq_id {C : Type*} [Category C] {X Y : C} {P : X ⟶ Y} {Q : Y ⟶ X} {R : X ⟶ Y}
    (h₁ : P ≫ Q = 𝟙 X) (h₂ : Q ≫ R = 𝟙 Y) : P = R := by
  rw [← Category.comp_id P, ← h₂, ← Category.assoc, h₁, Category.id_comp]

/-- The passage of the strand `true` through the word of the block `false` is the return of the strand `false` over
the word of the block `true` (the strands are symmetric, Lemma 15.16). -/
theorem cellStrand_pass_eq_adjoint :
    (StrandY true).pass (blockWord Y false) =
      (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY false).pass (blockWord Y true)) := by
  have hs : (StrandY true).pass (blockWord Y false) ≫ (StrandY false).pass (blockWord Y true) = 𝟙 _ :=
    InducedCategory.hom_ext (Y.symm true false)
  have h := eq_of_comp_eq_id_of_comp_eq_id hs
    (R := (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY false).pass (blockWord Y true)))
    (by kernel_exact (StrandY false).unitary' (blockWord Y true))
  kernel_exact h

/-- **The cross of the turned actions at a position is an opened bimodule map**: the slot twist of the realized
passage of the strand `true` through the word of the block `false`. -/
theorem cellCrossAt_obimod (hNX : CellNatural Y N R' X (Eb) ((StrandY true).pass (blockWord Y false)))
    (v : (Ob).V) : (Rb).OBimod (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v) := by
  unfold RecordDatum.SlotOrbit.mapAt
  exact RecordDatum.obimod_otwist (lawsb) _
    (obimod_realNat Y N R' X (Eb) hK hO (cellStrand_pass_actual Y true _) hNX)

set_option maxHeartbeats 3200000

set_option maxHeartbeats 8000000 in
/-- **The turned actions of the host of the cell on the unit cut by a block are the actions of one element of the
middle pair** at a record frame (Lemmas 13.27, 15.16 and 15.17), the cross `c` being the slot
twist of the realized passage of the strand `true` through the word of the block `false`. -/
theorem cellBent_turnedCut_element_realized (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuI).vacua.V) (i : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    letI := Pr
    (λ_ _).inv ≫ (((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ▷ _) ≫
        RecordDatum.wordRd (lawsb) ((CuI).vacua.turnedSideRU (BB) v hH) =
        elementActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          ((CuI).vacua.blockImage v hH ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
            twoBlockChart (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
              (RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))
              (RecordDatum.wordRd (lawsb) ((BB).chart v true)) (RecordDatum.wordRd (lawsb) ((BB).chart v false))) ∧
      (ρ_ _).inv ≫ (_ ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) ((CuI).vacua.turnedSideLU (BB) v hH) =
        elementActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          ((CuI).vacua.blockImage v hH ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
            twoBlockChart (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
              (RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))
              (RecordDatum.wordRd (lawsb) ((BB).chart v true)) (RecordDatum.wordRd (lawsb) ((BB).chart v false))) := by
  have hBo := cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have H1 := cellPassD_base_natural Y N R' X (Eb) hK hO hcup hpiv true false (hNS true) (hNS false) (hNB true true)
    (hNC false) (hNX true false)
  have H2 := cellPassDv_base_natural Y N R' X (Eb) hK hO hcup hpiv false true (hNS false) (hNS true) (hNC true)
    (hNX false true)
  have hD₀ := obimod_bentPassD₀ Y N R' X (Eb) hK hO true (hNB true true)
  have hDv₀ := obimod_bentPassDv₀ Y N R' X (Eb) hK hO false (hNB false false)
  have hF₀ : (Rb).OBimod (lawsb) (blockChartBent₀ Y N R' X (Eb) hK hO false) :=
    obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y false) (hNC false)
  have hc₀ : (Rb).OBimod (lawsb) (cellCross Y N R' X (Eb) hK hO true false) :=
    obimod_realNat Y N R' X (Eb) hK hO (cellStrand_pass_actual Y true _) (hNX true false)
  have hcv : (Rb).OBimod (lawsb) (cellRet Y N R' X (Eb) hK hO false true) := by
    have k := RecordDatum.obimod_oadj (X.adjoinWireDatum_laws (Eb) false)
      (obimod_realNat Y N R' X (Eb) hK hO (cellStrand_pass_actual Y false (blockWord Y true)) (hNX false true))
    rw [oadj_realNat Y N R' X (Eb) hK hO (cellStrand_pass_actual Y false (blockWord Y true))
      ((EActY).adjoint_mem (cellStrand_pass_actual Y false _))] at k
    exact k
  have hNt := RecordDatum.RecordVacua.passD_natural_of_orbit (B := (BB)) (by kernel_exact hBo) Pr hε (Ob) v v
    (fun k => RecordDatum.otwist_rightActD k _ _) (bentPassD₀ Y N R' X (Eb) hK hO true)
    (blockChartBent₀ Y N R' X (Eb) hK hO false) (cellCross Y N R' X (Eb) hK hO true false) hD₀ hF₀ hc₀ rfl rfl H1
  have hNf := RecordDatum.RecordVacua.passDv_return_natural_of_orbit (B := (BB)) (by kernel_exact hBo) Pr hε (Ob) v v
    (fun k => RecordDatum.otwist_leftActDv k _ _) (bentPassDv₀ Y N R' X (Eb) hK hO false)
    (blockChartBent₀ Y N R' X (Eb) hK hO true) (cellRet Y N R' X (Eb) hK hO false true) hDv₀ hcv rfl rfl H2
  have hcr : cellCross Y N R' X (Eb) hK hO true false = cellRet Y N R' X (Eb) hK hO false true :=
    realNat_of_eq Y N R' X (Eb) hK hO (cellStrand_pass_eq_adjoint Y) _ _
  have hE := congrArg (fun t => (CuI).vacua.blockImage v hH ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
    RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) t v)) hcr
  kernel_exact cellBent_turnedCut_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest (by kernel_exact hX) hNB
    hNC hNS (by kernel_exact Pr) (by kernel_exact hε) (by kernel_exact v) (by kernel_exact i) (by kernel_exact hH)
    (by kernel_exact RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))
    (by kernel_exact RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) (cellRet Y N R' X (Eb) hK hO false true) v))
    (by kernel_exact hNt) (by kernel_exact hNf) (by kernel_exact hE)

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
