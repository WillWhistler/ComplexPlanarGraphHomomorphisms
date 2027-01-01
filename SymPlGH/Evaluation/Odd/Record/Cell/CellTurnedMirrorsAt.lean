module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Decision.Spaces.Pair.LetterActionStar
public import SymPlGH.Evaluation.Odd.Record.Copy.CopySumRmul
public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyColumnChart
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCutMirrors
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mirror laws of the turned fused actions of the host of the cell at a record frame (Section 15)

Lemma 15.17 (the opposite action and the right trace; the reading of the diagonal at the common reference:
`κ(j_i ⊗ x) = x p_i`), Lemma 15.23.

* `RecordDatum.eqToHom_wordRd`: the cast of a word followed by a reading is the reading of the cast;
* `RNatCell.cellBent_turned_element_cupRmul`: **the element of the middle pair whose actions are the turned actions of
  the host of the cell on a cut unit is the coevaluation after the right multiplication by `γ`**, when the cut unit is
  a copy in the right-multiplication form whose columns chart to the coevaluation after right multiplications;
* `RNatCell.cellBent_turnedFused_mirrors`: **the mirror laws of the turned fused actions of the cut unit**
  (`RecordVacua.turnedFused_mirrors`), when `γ` is central and self-adjoint (`cupRmul_star`).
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

open scoped Notation.PhiV

set_option hygiene false in
local notation "GamY" => root • ∑ h, ∑ h', vc h h' • (Rb).prod (g h) (Γ h')

set_option maxHeartbeats 3200000

set_option maxHeartbeats 200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
