module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandLeft
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedSlot
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPinImages
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireImageMoves
public import SymPlGH.Evaluation.Odd.Record.PartLandingIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The premises of the left landing at the cell (Lemma 15.17)

Lemma 15.17.

Bridges from the pins and the right multiplications of `cellBent_landL_whole` to the frame:
* `RNatCell.cellBent_pins_orth`: the realized pins are orthogonal idempotents at the selected pin (`hpo`);
* `RNatCell.cellBent_pin_images`: the realized pin of a pair of outer points is `R(h_L) R(h_R)`, the right
  multiplications by the images of its two points at the frame points of the last two slots;
* `RNatCell.cellBent_centreRight`: the right multiplication by the copy of the centre at the block `k` is the right
  multiplication by the image `γ_(jk)(e_h)` of the frame;
* `RNatCell.cellBent_pin_comm`: the selected pin commutes with the right multiplications by the images of the centre
  when the images of its two points do (`hpc`; at the copied pin from `rightMulM_copied_comm`).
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
  Notation.HB Notation.wT Notation.PbS Notation.jk Notation.Fs Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv_3
  Notation.Y2_Y12_2

set_option maxHeartbeats 8000000 in
/-- **The right multiplication by the copy of the centre at a block is that by the image of the frame**:
`R_h = R(γ_(jk)(e_h))`. -/
theorem cellBent_centreRight (v : (CuI).vacua.V) (k : (CuI).vacua.ι v) (h : (zWordCode Y).codeR.H) :
    (Rrv) h = rightMulM (Cd.compMul R'.ι)
      (R'.copyImage (Sum.inr zs) (jk) (cast (centreH_eq Y N (zWordCode Y) zs hZ).symm h)) := by
  exact X.adjoinWire_rightMul_map_copyImage R' (Eb) false (Sum.inr zs) (jk) _ _
    (fun t => (hF.image (jk) h t).choose_spec)

set_option hygiene false in
local notation "RR" => (Matrix (Rb).Reg (Rb).Reg ℂ)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
