module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandSelect
public import SymPlGH.Evaluation.Odd.Record.BendTwistedRightMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin selection and the twisted right multiplications at a central cut (Theorem 15.1 and Lemma 15.17)

Theorem 15.1 and Lemma 15.17 (the
landing at the root cut `e = h c₀` with one vacuum `c*`).

For a central `e` lying under the twisted pin `t_a` (`e · (α_g b_t) = [t = t_a] e` for the pin columns `b_t`), the
twisted pins select `t_a` on `L_e` (`RNatCell.cellBent_hsel_of_under`, the premise `hsel` of the landings of both
labels). The twisted right multiplications by the images of the centre at any block commute with `L_e`
(`RNatCell.cellBent_hLR_of_central`, the premise `hLR` of the landing of each label).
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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_PhiV Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.dW_3 Notation.Bw_2
  Notation.BB_2 Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.BI_yE_etc Notation.Ib Notation.VCo
  Notation.HB Notation.wT Notation.PbS Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.HU_Qv Notation.Y2_Y12_2

set_option maxHeartbeats 8000000 in
/-- **The twisted right multiplications by the images of the centre commute with a central cut** (Lemma 15.17): at every
block `k` of the vacuum `v`, `(α_g R(γ_h) α_g⁻¹) L_e = L_e (α_g R(γ_h) α_g⁻¹)` for central `e`. -/
theorem cellBent_hLR_of_central (v : (CuI).vacua.V) (k : (CuI).vacua.ι v) {e : (Rb).Reg → X.L.K}
    (hz : (Rb).IsCentral e) :
    ∀ h, (αv * (Rrv) h * βv) * (Rb).leftMulC e = (Rb).leftMulC e * (αv * (Rrv) h * βv) := fun h =>
  ResolvedChargedData.bendWire_twisted_rightMul_comm (X := X) (E := Eb) ((Ob).shift v) hz _

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
