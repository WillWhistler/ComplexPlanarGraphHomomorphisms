module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootPair
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The residue of the data of a piece at a central cut (Lemma 15.17)

Lemma 15.17.

`RNatCell.RootLandPieceResidue`: for given slices `σ`, the data of `RNatCell.RootLandPieceData` that the frame does
not supply: a pin block `P` beside the cut on which `σ` and the column of the centre at the copied pin act by the same
scalars, and the point selections of the right label. The cable of the pair action is pinned
(`RNatCell.cellBent_exists_Gp2`). With the factors isometric and a
block whose pinned place cut fixes the reader they give `RootLandPieceData` (`RNatCell.rootLandPieceData_of_residue`).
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

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv Notation.Y2_Y12 Notation.x2 Notation.eJ
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ Notation.W2_cab_etc Notation.Y1 Notation.S0u_S0L_etc Notation.hg2

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The residue of the data of a piece at a central cut** (Lemma 15.17): for the slices `σ`. -/
def RootLandPieceResidue (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) : Prop :=
  ∃ (Pb : Matrix (Y1) (Y1) ℂ) (s : (zWordCode Y).codeR.H → ℂ),
    ((Rb).leftMulC c₀ ⊗ₖ (Pb ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
      ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo ∧
    (∀ h', σ h' * Pb = s h' • Pb) ∧
    (∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) h',
      (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' (oneSlotRefPt S)) * A * Pb = s h' • (A * Pb)) ∧
    (∀ PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ,
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s →
      ∃ (k : (CuI).vacua.ι v) (p j : (zWordCode Y).codeR.H),
      (∀ h, ((αv * (Rrv) h * βv) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) *
          (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
        if h = p then ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo else 0) ∧
      (∀ h', ((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ ((A ⊗ₖ Bm)ᴴ *
          (X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) h' (oneSlotRefPt S)) * (A ⊗ₖ Bm))) *
          (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
        if h' = j then ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo else 0) ∧
      (wv) (p, j) = 1)

set_option maxHeartbeats 8000000 in
/-- **The cable of the pair action is pinned** (Lemma 15.17): `G₂` is the realization of an actual map
of the cell (`heq_pairAct_realNat`), so its value is the sum over the pins of `F_s` beside readings `PG₂ s`
(`unitValC_pairAct_pinned_of_heq`). -/
theorem cellBent_exists_Gp2 (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNE : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends') (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    ∃ PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ,
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s := by
  have hu₂ : (CuI).vacua.host v ++ (x2) = cellWord Y N R' X (Eb) ((HostY).obj ⊗ (W2)) := by
    rw [hH]
    rfl
  have hv₂ : (x2) ++ (CuI).vacua.host v = cellWord Y N R' X (Eb) ((W2) ⊗ (HostY).obj) := by
    rw [hH]
    rfl
  have hl₂ : [(Rb).dual dW] ++ (CuI).vacua.host v = cellWord Y N R' X (Eb) (wireListWord Y [false] ⊗ (HB)) := by
    rw [hH]
    rfl
  have hw₂ : (x2) = cellWord Y N R' X (Eb) (W2) := rfl
  have hG := heq_pairAct_realNat Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC hNE hcup hpiv v hH hu₂
    hv₂ hl₂
  exact ⟨_, unitValC_pairAct_pinned_of_heq Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v hH (g2) (hg2) hu₂
    hw₂ hG⟩

set_option maxHeartbeats 8000000 in
/-- **The data of a piece at a central cut from its residue** (Lemma 15.17): with the factors isometric and a
block whose pinned place cut with the slices `σ` fixes the reader. -/
theorem rootLandPieceData_of_residue (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNE : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends') (hA : Aᴴ * A = 1) (hB : Bmᴴ * Bm = 1)
    (hD : ∃ k : (CuI).vacua.ι v, pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * Θo = Θo)
    (hr : RootLandPieceResidue Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH σ) :
    RootLandPieceData Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH := by
  obtain ⟨Pb, s, hKP, hσP, hQP, hR⟩ := hr
  exact ⟨σ, Pb, s, hA, hB, hKP, hσP, hQP, hD, hR, cellBent_exists_Gp2 Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF
    rest hNB hNC hNE hcup hpiv v hH⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
