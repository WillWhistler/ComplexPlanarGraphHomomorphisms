module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandCutOfReader
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned place cut with the weights read along the identity fixes the cut reader (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block unit; it suffices
to check this after the copied relative unit).

`RNatCell.RootLandPinsFixAt`: at a central cut `e`, a vacuum `v` and a block `k`, the pinned place cut with the
weights read along a permutation `π` of the points fixes the cut reader `Θ' = (L_e ⊗ 1) Θ`. At `π = id`
(`RNatCell.rootLandPinsFixAt_refl`) it follows from the fix of the reader `Θ` with the plain weights, since the cut
commutes with the twisted right multiplications.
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
/-- **The fix of the cut reader by the pinned place cut with the weights read along `π`** (Lemma 15.17): at the central
cut `c₀`, the vacuum `v` and the block `k`, `D_π Θ' = Θ'` with `Θ' = (L_(c₀) ⊗ 1) Θ`. -/
def RootLandPinsFixAt (c₀ : (Rb).Reg → X.L.K) (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ)
    (v : (CuI).vacua.V) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
    (π : (zWordCode Y).codeR.H ≃ (zWordCode Y).codeR.H) (k : (CuI).vacua.ι v) : Prop :=
  pinnedPlaceCut (Y₂ := Y2) αv βv (fun p => (wv) (p.1, π p.2)) (Rrv) σ *
      (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
    ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **At the identity the fix of the cut reader follows from the fix of the reader with the plain weights**
(Lemma 15.17): `D Θ = Θ` and `c₀` central give `D_id Θ' = Θ'`. -/
theorem rootLandPinsFixAt_refl (v : (CuI).vacua.V) (k : (CuI).vacua.ι v) {c₀ : (Rb).Reg → X.L.K}
    (hz : (Rb).IsCentral c₀) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ)
    (hD : pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * Θo = Θo) :
    RootLandPinsFixAt Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ Θo v σ (Equiv.refl _) k :=
  pinnedPlaceCut_fix_cutReader Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v k hz σ Θo hD

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
