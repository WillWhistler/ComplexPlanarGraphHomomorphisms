module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandLeftMulti
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRightMulti
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandCutOfUnit
public import SymPlGH.Evaluation.Odd.Record.PinCentreCopyCentral
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPieces
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLiveCut
public import SymPlGH.Util.InlineProofsAll
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelTerms

/-!
# A landing pair of blocks at the unit from the pin data of a piece (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`; the subscript follows the
copy).

`RNatCell.UnitPinData`: the data of a piece on the uncut copy `(A ⊗ B) Θ` of its reader at the twisted pins of its
vacuum: the twisted pins sum to the identity; each pin misses `Θ` or has its part on a pin block on which the slice
and the column of the centre read through `A` act by the same scalar (left), or reads the pair columns through
`A ⊗ B` as slices agreeing with the slices of the place cut carried along `π` (right); the pinned place cuts fix `Θ`;
on the left the piece is the sum of its copies, each read by the central cut of its own copy (`CopyCentralReads`:
each copy under one pin, and every centre image acting on it as an element commuting with all pins; Lemma 15.17), so
the twisted right multiplications commute with the pins there (`CopyCentralReads.comm`), and on the right they
commute with the pins on the copy. At the unit the register cut is the identity, so the commutations with it are
free, and the left landing `cellBent_landL_range_pinBlocks` and the carried right landing
`cellBent_landR_range_multi` (with the passages of the copies and the pinned cable, `cellBent_pairCable_pinned`)
give a landing pair (`RNatCell.copyMemberLandPair_unit_of_pins`).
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
  [nzP : NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [nonemptyR : Nonempty pair.rightSupport] [nonemptyL : Nonempty pair.leftSupport]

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
/-- **The twisted pins of a vacuum sum to the identity** (Lemma 15.17): the realized pins `R(K p_t)` sum to
`R(η') = 1` (`Fine.RefChain.sum_pinFactor`), and the twist by the slot shift of the vacuum is a conjugation. -/
theorem cellBent_twistedPins_sum (v : (CuI).vacua.V) : ∑ t, αv * Fs t * βv = 1 := by
  have hs : ∑ t : oneSlotPt S, Fs t = 1 := by
    show ∑ t : oneSlotPt S, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y t)) = 1
    rw [← (Cfc).sum_pinFactor]
    exact Fintype.sum_equiv (cellPairEquiv Y) _ _ (fun _ => rfl)
  have hαβ : αv * βv = 1 := by
    rw [← Matrix.map_mul, (Rb).slotAction_mul_inv (lawsb), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one, hαβ]

with_proofs_inline_all
set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The pin data of a piece on the uncut copy of its reader** (Lemma 15.17). -/
def UnitPinData (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  Aᴴ * A = 1 ∧
  (∃ (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
      (π : (zWordCode Y).codeR.H ≃ (zWordCode Y).codeR.H),
    (∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) t,
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo = 0 ∨
      ∃ (Pb : Matrix (Y1) (Y1) ℂ) (s : (zWordCode Y).codeR.H → ℂ),
        ((αv * Fs t * βv) ⊗ₖ (Pb ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
          ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo ∧
        (∀ h', σ h' * Pb = s h' • Pb) ∧
        ∀ h', (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) (π h') t) * A * Pb = s h' • (A * Pb)) ∧
    pinnedPlaceCut (Y₂ := Y2) αv βv (fun p => (wv) (p.1, π p.2)) (Rrv) σ * Θo = Θo ∧
    CopyCentralReads (fun t => αv * Fs t * βv) (fun h => αv * (Rrv) h * βv)
      (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)) ∧
  ∃ (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ)
      (π : (zWordCode Y).codeR.H ≃ (zWordCode Y).codeR.H),
    (∀ (PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ),
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s → ∀ t,
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo = 0 ∨
      ∃ σ' : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ,
        (∀ x, (X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) x t) * (A ⊗ₖ Bm) = (A ⊗ₖ Bm) * σ' x) ∧
        ∀ h', ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (σ h' - σ' (π h'))) * Θo) = 0) ∧
    pinnedPlaceCutJ αv βv (fun p => (wv) (p.1, π p.2)) (Rrv) σ * Θo = Θo ∧
    (∀ t h, ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)) =
      ((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)))

with_proofs_inline_all

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The residue of the pin data of a piece** (Lemma 15.17): at the block `k`, for the slices `σ` and
the pin blocks `P_t`, at every pin the slice and the column of the centre read through `A` act on `P_t` by one scalar,
and its copies are read by the central cuts of their own copies (`CopyCentralReads`); on the right, the data of
`UnitPinData`. -/
def UnitPinResidue (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ) :
    Prop :=
  (∃ s : oneSlotPt S → (zWordCode Y).codeR.H → ℂ, ∀ t, (∀ h', σ h' * Pb t = s t h' • Pb t) ∧
    ∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) h',
      (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) * A * Pb t = s t h' • (A * Pb t)) ∧
  CopyCentralReads (fun t => αv * Fs t * βv) (fun h => αv * (Rrv) h * βv)
    (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo) ∧
  ∃ (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ)
      (π : (zWordCode Y).codeR.H ≃ (zWordCode Y).codeR.H),
    (∀ (PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ),
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s → ∀ t,
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo = 0 ∨
      ∃ σ' : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ,
        (∀ x, (X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) x t) * (A ⊗ₖ Bm) = (A ⊗ₖ Bm) * σ' x) ∧
        ∀ h', ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (σ h' - σ' (π h'))) * Θo) = 0) ∧
    pinnedPlaceCutJ αv βv (fun p => (wv) (p.1, π p.2)) (Rrv) σ * Θo = Θo ∧
    (∀ t h, ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)) =
      ((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)))

with_proofs_inline_all
set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The residue of the pin data of a piece without the reading of its copies** (Lemma 15.17): the
first and the last part of `UnitPinResidue`; the reading of the copies by the central cuts of their own copies is
supplied separately (`unitPinResidue_of_rest`). -/
def UnitPinResidueRest (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (_k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ) :
    Prop :=
  (∃ s : oneSlotPt S → (zWordCode Y).codeR.H → ℂ, ∀ t, (∀ h', σ h' * Pb t = s t h' • Pb t) ∧
    ∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) h',
      (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) * A * Pb t = s t h' • (A * Pb t)) ∧
  ∃ (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ)
      (π : (zWordCode Y).codeR.H ≃ (zWordCode Y).codeR.H),
    (∀ (PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ),
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s → ∀ t,
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo = 0 ∨
      ∃ σ' : (zWordCode Y).codeR.H → Matrix (Y12) (Y12) ℂ,
        (∀ x, (X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) x t) * (A ⊗ₖ Bm) = (A ⊗ₖ Bm) * σ' x) ∧
        ∀ h', ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (σ h' - σ' (π h'))) * Θo) = 0) ∧
    pinnedPlaceCutJ αv βv (fun p => (wv) (p.1, π p.2)) (Rrv) σ * Θo = Θo ∧
    (∀ t h, ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)) =
      ((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)))

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The residue of the pin data from its rest and the reading of the copies** (Lemma 15.17). -/
theorem unitPinResidue_of_rest (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ)
    (hr : UnitPinResidueRest Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH k σ Pb)
    (hc : CopyCentralReads (fun t => αv * Fs t * βv) (fun h => αv * (Rrv) h * βv)
      (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * Θo)) :
    UnitPinResidue Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH k σ Pb :=
  ⟨hr.1, hc, hr.2⟩

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The pin data of a piece from its residue, the support of its pins and the fixing place cut** (Lemma 15.17): every
pin has its part on its pin block, and the pinned place cut at `k` fixes the reader. -/
theorem unitPinData_of_residue (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ)
    (hA : Aᴴ * A = 1)
    (hsupp : ∀ t, ((αv * Fs t * βv) ⊗ₖ (Pb t ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo)
    (hD : pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * Θo = Θo)
    (hr : UnitPinResidue Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH k σ Pb) :
    UnitPinData Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH := by
  obtain ⟨⟨s, hs⟩, hFRL, hright⟩ := hr
  exact ⟨hA, ⟨k, σ, Equiv.refl _, fun hu hv t => Or.inr ⟨Pb t, s t, hsupp t, (hs t).1, fun h' => (hs t).2 hu hv h'⟩,
    hD, hFRL⟩, hright⟩

set_option hygiene false in
local notation "rightPinsAt" k₁:max => fun h : (zWordCode Y).codeR.H =>
  ((Rn).rightMul (fun t => (hF.image ((Ab).act ((Ob).shift v)⁻¹ k₁) h t).choose)).map X.L.complexEmbedding

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
