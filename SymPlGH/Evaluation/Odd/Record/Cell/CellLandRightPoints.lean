module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitTurnedPinnedR
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRightPassed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried right operator of a block lands on a piece from the points read on it (Lemma 15.17)

Lemma 15.17 (the copies pass
the letters literally, `r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`; the subscript at the far end follows the copy),
Lemma 15.17.

The passages of the whole host through the wire letters pass every copy of the centre literally
(`cellWirePass₀_whole_centreCopy`), so the carried right operator of a block `k` is pinned with the literal pairing
`w(h, h')` (`RNatCell.cellBent_RCo_pinned`). On a piece `Y_(ij)` the transported index of Lemma 15.17 is carried by the
block: `RNatCell.cellBent_landR_points` lands `RCo k` on `M Θ` when the slot of `k` reads a point `p` on `Θ`, the
column slices `σ'` read the point `j` of the second letter on `Θ`, and `w(p, j) = 1`
(`land_of_pinnedCopyJ_points`).
-/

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
  (E : X.ExtendedReaders)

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
  Notation.HB Notation.wT Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.Y1 Notation.Y2_Y12 Notation.αv_βv_etc Notation.PhiV Notation.yE_RCo
  Notation.x2 Notation.S0u_S0L_etc Notation.eJ SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
