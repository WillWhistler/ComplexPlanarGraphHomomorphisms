module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCutElement
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsOps
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyChartStarTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The `*`-law of the elements of the cut units from the self-adjoint charts of the carried copies (Section 15)

Lemma 15.17 (the opposite action and the right trace: the right action of the lifted opposite is a
`*`-action, and the transported index is used at the far end of a passage), Section 15.

The element of the cut unit of the block `i` at the position `v` is `y_i = α_g (t • Φ ∘ ι ∘ c_(g⁻¹ i))`
(`cellBent_cutElement_eq_carried`), `t` of value `c_S`, which is real, so `t` is fixed by the conjugation of the
record. A self-adjoint operator `Ψ(Φ ∘ ι ∘ c_j)` of the chart of a carried copy then gives a self-adjoint `Ψ(y_i)`
(`oadj_stateOpO_twist_smul`), hence the `*`-law of `y_i` (`star_of_oadj_stateOpO`):

* `RNatCell.cellHostScale_conj`: `conj t = t` for `t` of value `c_S`;
* `RNatCell.cellTurnedStar_of_copyCharts`: **`CellTurnedStar` from the self-adjoint operators of the charts of the
  carried copies at the base**.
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

/-- **A self-adjoint operator of a state stays self-adjoint along an equation of states.** -/
theorem oadj_stateOpO_of_eq {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {y z : R.OMap [] [R.dual d, d]}
    (e : y = z) (h : oadj laws (stateOpO laws d hdd z) = stateOpO laws d hdd z) :
    oadj laws (stateOpO laws d hdd y) = stateOpO laws d hdd y :=
  e ▸ h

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
  Notation.ΦQb_ιPb_etc

/-- **The field element of value `c_S` is fixed by the conjugation of the record**: `c_S` is real. -/
theorem cellHostScale_conj (t : X.L.K) (ht : X.L.complexEmbedding t = cSb) : (Rb).conj t = t := by
  have hs : star (cSb) = cSb := by
    rw [star_mul', hadamardClassScale_adjoint, chartUnitScale_star]
  apply X.L.complexEmbedding.injective
  rw [(lawsb).conj_embedding, ht, starRingEnd_apply, hs]

set_option maxHeartbeats 1600000 in
include Np hN hper hNe hNm hNu rest in
/-- **The `*`-law of the elements of the cut units from the self-adjoint charts of the carried
copies** (Section 15): if the operator of the chart `Φ ∘ ι ∘ c_j` of every carried copy at the base
is self-adjoint, every
element `y_i` of a cut unit obeys the `*`-law of the middle pair. -/
theorem cellTurnedStar_of_copyCharts (t : X.L.K) (ht : X.L.complexEmbedding t = cSb)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hbase : ∀ j : Fin ((Rb).slots (Sum.inr zs)),
      RecordDatum.oadj (lawsb) (RecordDatum.stateOpO (lawsb) dW (BB).hdd
          (show (Rb).OMap [] [(Rb).dual dW, dW] from RecordDatum.ocomp (RLn) (ΦQb)
            (RecordDatum.ocomp (RLn) (RNιb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j)))) =
        RecordDatum.stateOpO (lawsb) dW (BB).hdd
          (show (Rb).OMap [] [(Rb).dual dW, dW] from RecordDatum.ocomp (RLn) (ΦQb)
            (RecordDatum.ocomp (RLn) (RNιb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j)))) :
    CellTurnedStar Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest := by
  intro v hH i
  have hpivN : (Rn).PivotalBends' := X.adjoinWireDatum_pivotalBends' (Eb) false
  have hl := X.bendWirePair_laws R' (Eb) (snake_b) hpivN rfl
  have hy := obimod_cutElement Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC hNX v i hH
  have e := cellBent_cutElement_eq_carried Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest t ht v i hH
  have hsa := RecordDatum.oadj_stateOpO_twist_smul (laws := lawsb) ((Ob).shift v) (BB).hdd t
    (cellHostScale_conj R' X E t ht) _ (hbase ((Ab).act ((Ob).shift v)⁻¹ i))
  have hself := RecordDatum.oadj_stateOpO_of_eq (BB).hdd e hsa
  kernel_exact RecordDatum.star_of_oadj_stateOpO (BB).hdd (X.bendWirePairW R' (Eb) (snake_b)) hl.1 hy (kcast% hself)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
