module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyLaw
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostIotaIncl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnChartBase
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTwist
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The element of the cut unit of the host of the cell is a twisted multiple of a carried copy (Section 15)

Lemma 15.17 (the transported index is used at the far end of a passage; `κ(j_i ⊗ x) = x p_i`),
Lemma 13.27 (the data at a position are the slot twists of the data at the base).

The opened chart `Φ_v = pairMidO ∘ (F_v,false ⊗ F_v,true) ∘ c_v` of the two blocks at the position `v` of the slot
orbit is the slot twist by the permutation `g` of `v` of the chart `Φ₀` at the base, and the cut unit of the block `i`
at `v` is the twist of the copy `c_j`, `j = g⁻¹ i` (`cellWireCell_cutUnit_copy`). At the base `Φ₀ = t • (Φ ∘ ι)` for
the realized chart `Φ = realNat hostChartPad` of the host letters, the realized inclusion `ι` of the vacuum letters
and `t` of value `c_S` (`realNat_cellPhi_eq_incl`). So:

* `RNatCell.cellBent_cutElement_eq_carried`: **`y_i = Φ_v ∘ (cut unit) = α_g (t • Φ ∘ ι ∘ c_(g⁻¹ i))`**, the element
  of the middle pair of the turned actions beside the cut unit is the twisted multiple of the chart of the carried copy;
* `RNatCell.cellBent_cutElement_cut`: **a cut law `Ψ(Φ ∘ ι ∘ c_j) p = R_k p` of the carried copy gives
  `Ψ(y_i) (α_g p) = R_(α_g (t k)) (α_g p)`** for the operator `Ψ` of the element on `W`.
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


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀

set_option hygiene false in
local notation "snake_b" => RecordDatum.adjoinWire_snake (X.fusedBend_snake (Eb).srt (Eb).readerL)
  (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dual (Eb).srt (Eb).readerL)
    (X.fusedWire_laws (Eb).srt (Eb).readerL false))

set_option hygiene false in
local notation "SWB" => RecordDatum.fusedSelfPairing (laws := X.bendWireDatum_laws (Eb) false)
  RecordDatum.wireDual (X.bendWirePairD R' (Eb) (snake_b)) (X.bendWirePairW R' (Eb) (snake_b)) true

open scoped Notation.PhiB Notation.cupW Notation.epsAt Notation.ΦQb_ιPb_etc

set_option maxHeartbeats 1600000 in
/-- **The opened chart of the base pair after a copy of the centre is a multiple of the chart of the carried copy**
(Lemma 15.17): `Φ₀ ∘ c_j = t • (Φ ∘ ι ∘ c_j)` for `t` of value `c_S`. -/
theorem cellBent_baseChart_copy (t : X.L.K) (ht : X.L.complexEmbedding t = cSb) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (j : Fin ((Rb).slots (Sum.inr zs))) :
    RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiB))
        (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j) =
      t • RecordDatum.ocomp (RLn) (ΦQb)
        (RecordDatum.ocomp (RLn) (RNιb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j)) := by
  have a := realNat_cellPhi_eq_incl Y N R' X (Eb) hK hO t ht
  have b1 := realNat_cellPhi Y N R' X (Eb) hK hO (cupWire_actual Y) (X.adjoinWireDatum_pivotalBends' (Eb) false)
  have e := congrArg (fun F => RecordDatum.ocomp (RLn) F (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j))
    (b1.symm.trans a)
  have e2 := (ocomp_smul_left (laws := RLn) t _ (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j)).trans
    (congrArg (t • ·) (RecordDatum.ocomp_assoc (laws := RLn) (ΦQb) (RNιb)
      (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j)).symm)
  exact e.trans e2

set_option maxHeartbeats 1600000 in
/-- **The element of the cut unit at a position is the twisted multiple of the chart of a carried
copy** (Section 15): `Φ_v ∘ (cut unit of i at v) = α_g (t • Φ ∘ ι ∘ c_(g⁻¹ i))`, `g` the permutation
of `v`, `t` of value
`c_S`. -/
theorem cellBent_cutElement_eq_carried (t : X.L.K) (ht : X.L.complexEmbedding t = cSb) (v : (CuI).vacua.V)
    (i : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV))
        (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v i) ((CuI).vacua.unit v)) =
      RecordDatum.otwist (lawsb) ((Ob).shift v) (kapp% (@id ((Rb).OMap [] [(Rb).dual dW, dW]))
        (t • RecordDatum.ocomp (RLn) (ΦQb) (RecordDatum.ocomp (RLn) (RNιb)
          (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) ((Ab).act ((Ob).shift v)⁻¹ i))))) := by
  have hc := kapp% (cellWireCell_cutUnit_copy Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest) v i
  have hLL : (Rb).LeftLinear (RecordDatum.ocast (Rb) hH.symm rfl (PhiB)) :=
    RecordDatum.leftLinear_ocast hH.symm rfl
      (RecordDatum.leftLinear_ocomp_of_left (lawsb) (RecordDatum.obimod_pairMidO (laws := lawsb) dW (BB).hdd).1 _)
  have htw := RecordDatum.otwist_ocomp (laws := lawsb) ((Ob).shift v) hLL
    (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) ((Ab).act ((Ob).shift v)⁻¹ i))
  have hΦ : RecordDatum.otwist (lawsb) ((Ob).shift v) (RecordDatum.ocast (Rb) hH.symm rfl (PhiB)) =
      RecordDatum.ocast (Rb) hH.symm rfl (PhiV) :=
    (RecordDatum.otwist_ocast (laws := lawsb) ((Ob).shift v) hH.symm rfl _).trans
      (congrArg (RecordDatum.ocast (Rb) hH.symm rfl)
        (RecordDatum.otwist_twoBlockChartO (laws := lawsb) ((Ob).shift v) dW (BB).hdd
          (cellCross Y N R' X (Eb) hK hO true false) (cellChartRec Y N R' X (Eb) hK hO true)
          (cellChartRec Y N R' X (Eb) hK hO false)))
  have hb := cellBent_baseChart_copy Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest t ht v hH
    ((Ab).act ((Ob).shift v)⁻¹ i)
  kernel_exact (congrArg (RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV))) hc).trans
    ((congrArg (fun F => RecordDatum.ocomp (lawsb) F (RecordDatum.otwist (lawsb) ((Ob).shift v)
      (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) ((Ab).act ((Ob).shift v)⁻¹ i)))) hΦ.symm).trans
      (htw.symm.trans (congrArg (RecordDatum.otwist (lawsb) ((Ob).shift v)) hb)))

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
