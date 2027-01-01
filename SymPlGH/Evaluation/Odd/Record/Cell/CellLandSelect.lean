module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandLeftProducer
public import SymPlGH.Evaluation.Odd.Record.PinLeftMulComm
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight
public import SymPlGH.Evaluation.Odd.Record.CodeImageStar
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin selection of the landing at the cell (Lemma 15.17)

Lemma 15.17 (the operation sends the `c` copy of the input to the `c` summand of the output),
Lemma 15.17.

`RNatCell.cellBent_hFsel`: **the twisted pins select the copied pin `t_a` on `M K₀`**,
`((α_g F_t α_g⁻¹) ⊗ 1) (M K₀) = [t = t_a] M K₀` with `M = L_(c₀) ⊗ (A ⊗ B)`, when the range of the cut `K₀` lies under
the twisted pin `t_a`: the realized pins are right multiplications by orthogonal pins (`cellBent_pins_orth`), the
product of the datum read in `ℂ` is the compressed product of the frame, and a twisted right multiplication commutes
with every left multiplication (`RecordDatum.twistedPins_select_of_range`). This is the premise `hFsel` of the left
landing and, with the same `M` and `K₀`, of the right landing. `RNatCell.cellBent_hFsel_of_sel` gives the same
selection from the selection of the pins on `L_(c₀)` alone, for every `K₀`, and `RNatCell.cellBent_hFsel_of_under`
from a central `c₀` lying under the twisted pin `t_a`: `c₀ · (α_g b_t) = [t = t_a] c₀` for the pin columns `b_t`.
-/

@[expose] public section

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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX Notation.HB Notation.wT Notation.PbS Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv_4 Notation.Y2_Y12

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
