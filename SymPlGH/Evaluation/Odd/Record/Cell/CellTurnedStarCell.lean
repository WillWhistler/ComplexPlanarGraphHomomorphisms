module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedStarChart
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostActRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The `*`-law of the elements of the cut units of the bent cell (Section 15)

See Section 15.

The dagger law of the realized action of the uncut host on `d` (`cellHostAct_record_adjoint`) is the premise of
`cellTurnedStar_of_chartAct`:

* `RNatCell.cellTurnedStar_cell`: **`CellTurnedStar` at the bent cell**, from the bimodule property of the realized
  chart of the host letters (`obimod_hostChartPad`) and the naturality of the inclusion of the vacuum letters.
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


namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The dagger law of a chart action along an equation of charts.** -/
theorem chartActO_adjoint_of_eq {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    {Φ Φ' : R.OMap H [R.dual d, d]} (e : Φ = Φ') {E : R.OMap H H} {μ : R.OMap (H ++ H) H} {η : R.OMap [] H}
    (hA : (wordDagger laws).adjoint (((⟨[d]⟩ : WordCat laws) ◁ wordRd laws E) ≫
        wordRd laws (chartActO laws d hdd Φ')) =
      (ρ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ : WordCat laws) ◁ (wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ))) ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv ≫ (wordRd laws (chartActO laws d hdd Φ') ▷ (⟨H⟩ : WordCat laws))) :
    (wordDagger laws).adjoint (((⟨[d]⟩ : WordCat laws) ◁ wordRd laws E) ≫
        wordRd laws (chartActO laws d hdd Φ)) =
      (ρ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ : WordCat laws) ◁ (wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ))) ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv ≫ (wordRd laws (chartActO laws d hdd Φ) ▷ (⟨H⟩ : WordCat laws)) :=
  e ▸ hA

end RecordDatum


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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_PhiV Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.dW_3 Notation.Bw_2
  Notation.BB_2 Notation.C₀ Notation.snake_b Notation.SWB Notation.PhiB_2 Notation.cupW Notation.epsAt
  Notation.ΦQb_ιPb_etc Notation.eHb_mHb_etc

set_option hygiene false in
local notation "PhiI" => (show (Rb).OMap (hWW) [(Rb).dual dW, dW] from RecordDatum.ocomp (RLn) (ΦQb) (RNιb))

open scoped Notation.WQ

set_option maxHeartbeats 1600000 in
include Np hN hper hNe hNm hNu rest in
/-- **`CellTurnedStar` at the bent cell** (Section 15): every element of a cut unit obeys the
`*`-law of the middle pair. -/
theorem cellTurnedStar_cell (t : X.L.K) (ht : X.L.complexEmbedding t = cSb)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hΦQ : (Rn).OBimod (RLn) (ΦQb)) (hNι : CellNatural Y N R' X (Eb) (ιPb)) :
    CellTurnedStar Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest := by
  have e := ocomp_realNat Y N R' X (Eb) hK hO (cellHostIncl_actual_Y Y) (hostChartPad_actual Y)
  have hΦ : (Rn).OBimod (RLn) (RecordDatum.ocomp (RLn) (ΦQb) (RNιb)) :=
    RecordDatum.obimod_ocomp hΦQ (obimod_realNat Y N R' X (Eb) hK hO (cellHostIncl_actual_Y Y) hNι)
  have hA := cellHostAct_record_adjoint Y N R' X (Eb) hK hO (cupWire_actual Y)
    (X.adjoinWireDatum_pivotalBends' (Eb) false) (e ▸ hΦ) hNe hNm hNu
  have hA' := RecordDatum.chartActO_adjoint_of_eq rfl e hA
  kernel_exact cellTurnedStar_of_chartAct Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest t ht hNB hNC hNX
    (kcast% hΦ) (kcast% hA')

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
