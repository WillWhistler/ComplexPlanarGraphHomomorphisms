module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandUnitPins
public import SymPlGH.Evaluation.Odd.Record.LandPinAgree
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A landing pair of blocks at the unit from the agreement of slice and column on the pin parts of a piece
(Lemma 15.17)

Lemma 15.17 (reading the diagonal at the common reference: on an opened copy the centre acts on the letter at each
pin by a multiple of the block of the pin, the copy including the joint spectral choice, and the subscript follows
the copy).

The left landing of a block on the uncut copy `(A ⊗ B) Θ` of the reader of a piece needs, at each twisted pin, only
that the slice `σ_(h')` of the centre and its column `ξ Q_(h', t)` read through `A` agree on the part of `Θ` under the
pin (`RNatCell.cellBent_landL_range_agree`). The scalar of the slice may depend on the copy inside the pin block, so
no scalar per pin is asked. `RNatCell.UnitPinResidueRestA` is the residue of the pin data in this form: the left
agreement on the pin parts and the right data of `UnitPinResidue`; with the reading of the copies by the central cuts
of their own copies (`CopyCentralReads`) it gives `RNatCell.UnitPinResidueA`, which gives a landing pair at the unit
(`RNatCell.copyMemberLandPair_unit_of_residueA`). The right data follow from the left agreement by the mirror argument
(`RNatCell.unitPinRight_of_left`): the right slices are the left ones beside the identity of `Wᵛ`, and the right
column read through `A ⊗ B` agrees with the left column beside the identity on the pin parts.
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
/-- **The residue of the pin data of a piece in agreement form** (Lemma 15.17): on the
part of `Θ` under each twisted pin, the slice `σ_(h')` agrees with the column `ξ Q_(h', t)` read through `A` (left);
and, for every pinned reading of the pair cable, the right column `ξ Q^J_(h', t)` agrees with the left column beside
the identity of `Wᵛ`, read through `A ⊗ B`, on the same part (right). -/
def UnitPinResidueRestA (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) : Prop :=
  (∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) t h',
    ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
      (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ ((σ h' - Aᴴ * (X.L.complexEmbedding (cellTurnedScale Y X) •
        (Qv) h' t) * A) ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo) = 0) ∧
  ∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
    (hv : [dW] = cellWord Y N R' X (Eb) (wT))
    (PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
      (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ),
    (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s → ∀ t h',
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (((X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) ⊗ₖ
          (1 : Matrix (Y2) (Y2) ℂ) - X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) h' t) * (A ⊗ₖ Bm))) *
          Θo) = 0

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The agreement of slice and column on the head blocks** (Lemma 15.17): on the block `P_t` of the letter
the slice and the column read through `A` agree, `A σ_(h') P_t = ξ Q_(h', t) A P_t` (for instance from the copies of
`P_t`, `blockAgree_of_copies₂`), and for every pinned reading of the pair cable the right column agrees with the left
one beside the identity of `Wᵛ`, read through `A ⊗ B`, on the part of `Θ` under each twisted pin. -/
def UnitPinBlockAgree (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ) : Prop :=
  (∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) t h',
      A * σ h' * Pb t = (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) * A * Pb t) ∧
  ∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
    (hv : [dW] = cellWord Y N R' X (Eb) (wT))
    (PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
      (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ),
    (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s → ∀ t h',
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
        (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (((X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) ⊗ₖ
          (1 : Matrix (Y2) (Y2) ℂ) - X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) h' t) * (A ⊗ₖ Bm))) *
          Θo) = 0

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The residue in agreement form from the agreement on the head blocks** (Lemma 15.17): when the part of
`Θ` under each twisted pin `t` lies on the block `P_t` of the letter, `UnitPinBlockAgree` gives
`UnitPinResidueRestA` (`pinAgree_of_blockAgree`). -/
theorem unitPinResidueRestA_of_block (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : oneSlotPt S → Matrix (Y1) (Y1) ℂ) (hA : Aᴴ * A = 1)
    (hsupp : ∀ t, ((αv * Fs t * βv) ⊗ₖ (Pb t ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
      ((αv * Fs t * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo)
    (hb : UnitPinBlockAgree Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH σ Pb) :
    UnitPinResidueRestA Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest A Bm Θo v hH σ :=
  ⟨fun hu hv t h' => pinAgree_of_blockAgree (αv * Fs t * βv) A (σ h')
    (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) (Pb t) Θo hA (hsupp t) (hb.1 hu hv t h'), hb.2⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
