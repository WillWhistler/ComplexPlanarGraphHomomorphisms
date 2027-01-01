module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandUnitPinsAgree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandCutOfUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootLandParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLiveCut
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.LandCutReader
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelTerms

/-!
# A landing pair of blocks at a central cut from the pin data of the cut reader (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block unit, the subscript
following the copy; it suffices to check this after the copied relative unit).

At a central cut `e` the copy `(L_e ⊗ (A ⊗ B)) Θ` of the reader is the uncut copy `(1 ⊗ (A ⊗ B)) Θ'` of the cut
reader `Θ' = (L_e ⊗ 1) Θ`, so a landing pair at the unit for `Θ'` is a landing pair at `e` for `Θ`
(`RNatCell.copyMemberLandPair_of_cutReader`). The landing pair at the unit from the residue of the pin data in
agreement form (`copyMemberLandPair_unit_of_residueA`) then gives the landing pair at `e` from the pin data of the cut
reader, per twisted pin of the vacuum, with no pin selected (`RNatCell.copyMemberLandPair_cut_of_residueA`). On the
right this is the landing fix per pin: at each pin the right column agrees with the left one beside the identity of
`Wᵛ` on the part of the cut reader under the pin, and the right slices are the left ones beside the identity. The pin
data of the reader carry to the cut reader (`RNatCell.unitPinResidueRestA_cut`,
`RNatCell.pinnedPlaceCut_fix_cutReader`).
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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX Notation.HB Notation.wT Notation.PbS Notation.HU
  Notation.PbC Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv Notation.Y2_Y12 Notation.Y1 Notation.x2
  Notation.S0u_S0L_etc Notation.eJ SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ


set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The pinned place cut fixes the cut reader at a central cut when it fixes the reader** (Lemma 15.17). -/
theorem pinnedPlaceCut_fix_cutReader (v : (CuI).vacua.V) (k : (CuI).vacua.ι v) {c₀ : (Rb).Reg → X.L.K}
    (hz : (Rb).IsCentral c₀) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ)
    (hD : pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * Θo = Θo) :
    pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
      ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo :=
  pinnedPlaceCut_fix_cut αv βv (wv) (Rrv) σ ((Rb).leftMulC c₀)
    (cellBent_hLR_of_central Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v k hz) Θo hD

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
