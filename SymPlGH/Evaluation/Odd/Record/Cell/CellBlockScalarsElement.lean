module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpProj
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpExt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScaleReal
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The element of the middle pair beside a cut unit and the values of the turned actions (Lemma 15.17)

Lemma 15.17 (at the common reference the diagonal is read by `κ(j_i ⊗ x) = x p_i`),
Lemmas 15.16 and 15.17.

The opened chart takes the cut unit of the block `i` at `v` to an element `y_i` of the middle pair `[Wᵛ, W]`
(`RNatCell.cellBent_turned_element`, `RNatCell.obimod_cutElement`). The turned actions of the host beside the cut unit
are `ξ` times the operators of `y_i` on `W` and on `Wᵛ` (`RNatCell.cellBent_turnedSide_values_of_element`).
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

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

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
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo

set_option maxHeartbeats 2700000 in
/-- **The element of the middle pair of the turned actions beside the cut unit** (Lemma 15.17): the turned
actions of the host on the cut unit of the block `i` at `v` are the actions of its opened chart `y_i`. -/
theorem cellBent_turned_element (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuI).vacua.V) (i : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    letI := Pr
    (λ_ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
        (((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫
        RecordDatum.wordRd (lawsb) ((CuI).vacua.turnedSideRU (BB) v hH) =
        elementActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩ (RecordDatum.wordRd (lawsb) (yE i)) ∧
      (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) ((CuI).vacua.turnedSideLU (BB) v hH) =
        elementActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩ (RecordDatum.wordRd (lawsb) (yE i)) := by
  letI := Pr
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hc₀ : (Rb).OBimod (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v) :=
    cellCrossAt_obimod (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) (hNX := hNX true false) (v := v)
  have hΦ₀ := RecordDatum.obimod_ocomp (RecordDatum.obimod_pairMidO (laws := lawsb) dW (BB).hdd)
    (RecordDatum.obimod_ocomp (RecordDatum.obimod_otensor (hBo.chart v false) (hBo.chart v true)) hc₀)
  have hΦ := RecordDatum.obimod_ocast (R := Rb) (laws := lawsb) hH.symm rfl hΦ₀
  have hw := RecordDatum.wordRd_twoBlockChart (BB).hdd Pr hε hc₀ (hBo.chart v true) (hBo.chart v false)
  have hφ :
      (CuI).vacua.blockImage v hH ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
      twoBlockChart (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
        (RecordDatum.wordRd (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))
        (RecordDatum.wordRd (lawsb) ((BB).chart v true)) (RecordDatum.wordRd (lawsb) ((BB).chart v false)) =
      ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫ RecordDatum.wordRd (lawsb)
        (RecordDatum.ocast (Rb) hH.symm rfl (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
          (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BB).chart v false) ((BB).chart v true))
            ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v)))) := by
    have e1 := congrArg (fun t => (((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
      eqToHom (congrArg (RecordDatum.WordCat.mk (laws := lawsb)) hH)) ≫ t) hw
    have e2 := congrArg (fun t => ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫ t)
      (RecordDatum.wordRd_ocast_src (lawsb) hH.symm
        (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
        (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BB).chart v false) ((BB).chart v true))
          ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))))
    kernel_exact e1.trans ((Category.assoc _ _ _).trans e2.symm)
  have hu := (CuI).vacua.obimod_unit v
  have hq := (CuI).vacua.obimod_Q v i
  have huq := RecordDatum.wordRd_ocomp (lawsb) hu hq
  have hv := RecordDatum.wordRd_ocomp (lawsb) (RecordDatum.obimod_ocomp hq hu) hΦ
  have hel := hφ.trans ((congrArg (fun t => t ≫ RecordDatum.wordRd (lawsb)
    (RecordDatum.ocast (Rb) hH.symm rfl (PhiV))) huq.symm).trans hv.symm)
  obtain ⟨hR, hL⟩ := cellBent_turnedCut_element_realized Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB
    hNC hNS hNX hcup hpiv Pr hε v i hH
  exact ⟨hR.trans (congrArg (elementActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩) hel),
    hL.trans (congrArg (elementActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩) hel)⟩

/-- The element of the middle pair beside a cut unit is a bimodule map, from the naturality of the block passages and
cell charts. -/
theorem obimod_cutElement (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (v : (CuI).vacua.V) (i : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    (Rb).OBimod (lawsb) (yE i) := by
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hc₀ : (Rb).OBimod (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v) :=
    cellCrossAt_obimod (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) (hNX := hNX true false) (v := v)
  have hΦ₀ := RecordDatum.obimod_ocomp (RecordDatum.obimod_pairMidO (laws := lawsb) dW (BB).hdd)
    (RecordDatum.obimod_ocomp (RecordDatum.obimod_otensor (hBo.chart v false) (hBo.chart v true)) hc₀)
  have hΦ := RecordDatum.obimod_ocast (R := Rb) (laws := lawsb) hH.symm rfl hΦ₀
  exact RecordDatum.obimod_ocomp hΦ (RecordDatum.obimod_ocomp ((CuI).vacua.obimod_Q v i) ((CuI).vacua.obimod_unit v))

set_option maxHeartbeats 2700000 in
/-- **The turned actions of the host beside the cut unit are the operators of its element** (Lemma 15.17):
with `y_i` the opened chart of the cut unit of the block `i` at `v`, the left turned action on `W` is `ξ a(1 ⊗ y_i)`
and the right turned action on `Wᵛ` is `ξ a'(y_i ⊗ 1)`. -/
theorem cellBent_turnedSide_values_of_element (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuI).vacua.V) (i : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (ξ : X.L.K) :
    (Rb).unitValC (lawsb) (RecordDatum.stateActO (lawsb)
        (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v i) ((CuI).vacua.unit v))
        ((CuI).vacua.turnedSideR (BB) ξ v i hH)) =
      X.L.complexEmbedding ξ • (Rb).unitValC (lawsb)
        (RecordDatum.ocomp (lawsb) (RecordDatum.rightActD (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (yE i))) ∧
    (Rb).unitValC (lawsb) (RecordDatum.stateActRO (lawsb)
        (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v i) ((CuI).vacua.unit v))
        ((CuI).vacua.turnedSideL (BB) ξ v i hH)) =
      X.L.complexEmbedding ξ • (Rb).unitValC (lawsb)
        (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW]))) := by
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hyb := obimod_cutElement Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC hNX v i hH
  obtain ⟨hR, hL⟩ := cellBent_turned_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS hNX
    hcup hpiv Pr hε v i hH
  exact ⟨RecordDatum.RecordVacua.unitValC_turnedSideR_of_element hX ξ v i hH hBo
      ((CuI).vacua.obimod_unit v) ((CuI).vacua.obimod_Q v i) Pr hε hyb hR,
    RecordDatum.RecordVacua.unitValC_turnedSideL_of_element hX ξ v i hH hBo
      ((CuI).vacua.obimod_unit v) ((CuI).vacua.obimod_Q v i) Pr hε hyb hL⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
