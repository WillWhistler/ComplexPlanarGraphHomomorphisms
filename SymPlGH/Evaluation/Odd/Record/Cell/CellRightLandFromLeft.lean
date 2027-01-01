module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightLandForward
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedCutUnitBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentUnitSums
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightBlockTotal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A right block lands on the copy of a member reader from the left witness (Lemma 15.17)

See Lemma 15.17.

From the actual left block fixing the cut member reader, the local laws of the cell and the comparison and pin data,
some right block fixes the same cut reader (`RNatCell.cellBent_rightLand_from_left`): the unit chart, the sums and the
products of the cut units give the middle data of the right blocks, and the forward landing gives the block.
-/

@[expose] public section

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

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

noncomputable section Bent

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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.HB Notation.wT Notation.jk Notation.Fs Notation.Bc Notation.Cc Notation.Y1 Notation.Y2_Y12 Notation.αv_βv_etc
  Notation.PhiV Notation.yE_RCo Notation.x2 Notation.S0L

open SymPlGH.Even.Record (actionReader)

open scoped Notation.TLo Notation.LX

set_option maxHeartbeats 4700000 in
/-- A right block lands on the copy of a member reader, from the left witness. -/
theorem cellBent_rightLand_from_left (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (I : CellBentData Y Np R' X E) (hP : ∀ l, (N.family.code l).P = 1)
    (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range) (hA : CellHostCrossInputs Y N R' X (Eb))
    (hT : CellTurnedModLaws hK hO hA (cellTurnedScale Y X))
    {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : realNat Y N R' X (Eb) hK hO (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (X.adjoinWireDatum_laws (Eb) false) (cellWord Y N R' X (Eb) (𝟙_ _))))
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (sJ : Bool ⊕ N.τ) (iJ : Fin (Fintype.card (Cd.X sJ)))
    (p : Matrix (Y12) ((N.family.code sJ).H × (Y12)) ℂ) (hp : (N.family.code sJ).PlaceAction p)
    (eP : (Y12) ≃ (Y12)) (e : (Rb).Reg → X.L.K)
    (hAt : ∃ c, ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).IsAtom c ∧ (Rb).prod c e = e)
    (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ) (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ)
    (hD : (show Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ from
      (actionReader R'.toSlotFrame.mul (R'.copyImage sJ iJ) (fun c => (placeSlice p c)ᴴ)).submatrix
        (Equiv.prodCongr (Equiv.refl _) eP) (Equiv.prodCongr (Equiv.refl _) eP)) *
      (((Rb).leftMulC e ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) = ((Rb).leftMulC e ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo)
    (hne : ((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo ≠ 0)
    (hvf : MatOverL X.L (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo))
    (kL : (CuI).vacua.ι v)
    (hi : LX (TLo kL) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo) = ((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo)
    (f : Matrix (N.family.code sJ).H (N.family.code (Sum.inr zs)).H ℂ)
    (hf0 : MatrixPassNatural ((frobPairCarrier period N.V' N.W' 0).pass (Sum.inr zs))
      ((frobPairCarrier period N.V' N.W' 0).pass sJ) f)
    (hf : ∀ l, MatrixPassNatural (N.family.T (Sum.inr zs) l) (N.family.T sJ l) f)
    (Mz : (N.family.code (Sum.inr zs)).H → Matrix (Y2) (Y2) ℂ)
    (hFwd : ∀ m, (∑ c, passageBlock (((X.adjoinWireLetterCarrier R' E false dW).ofEquiv (Equiv.prodPUnit _)).pass
        (Sum.inr zs)) c m ⊗ₖ Mz c) * (A ⊗ₖ Bm) =
      (A ⊗ₖ Bm) * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p eP) c))
    (hpassR : ∀ k : (CuI).vacua.ι v, RecordDatum.ocomp (lawsb) ((p₀) ((Rb).dual dW))
        (RecordDatum.otensor (lawsb) ((c₀b) (jk)) (RecordDatum.oid (lawsb) [(Rb).dual dW])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) ((c₀b) (jk)))
    (hce : ∀ k : (CuI).vacua.ι v, RecordDatum.ocomp (lawsb) (eH) ((c₀b) (jk)) = (c₀b) (jk))
    (P₁ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim ((((AlphY).rword (HostY).obj).map (cw)) ++ [(Rb).dual dW])) ℂ)
    (hP₁ : (Rb).unitValC (lawsb) (RecordDatum.ocomp (lawsb) (S0L)
        (RecordDatum.letterCable (lawsb) (eH) (p₀) [(Rb).dual dW])) = ∑ t, Fs t ⊗ₖ P₁ t)
    (hQ : ∀ b, (X.L.complexEmbedding (cellBlockRoot Y X) * X.L.complexEmbedding (cellTurnedScale Y X)) •
        (P₁ (oneSlotRefPt S) * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) (oneSlotRefPt S))) =
      Mz (Equiv.cast (centreH_eq Y N (zWordCode Y) zs hZ).symm b)) :
    ∃ k : (CuI).vacua.ι v, (RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo) = ((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo := by
  letI : Fintype ((CuI).vacua.ι v) := inferInstanceAs (Fintype (Fin ((Rb).slots (Sum.inr zs))))
  letI : DecidableEq ((CuI).vacua.ι v) := instDecidableEqFin ((Rb).slots (Sum.inr zs))
  have uch := cellBent_unitChart_at Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hxc hpx v hH
  have hsw := cell_sum_words Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX v
  have hc := cellBent_cutUnits_after_units Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS
    hNX hxc v hH hsw uch.choose uch.choose_spec.2
  have hb := cellBent_turnedCutUnit_blocks Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hE hA hT hNB hNC v hH
  have m := cellBent_right_middle_consumer Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS hNX
    hcup hpiv Pr hε hxc hpx v hH uch.choose hc hb (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo) kL hi
  have h := m.choose_spec
  kernel_exact cellBent_rightLand_of_forward Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS
    hNX hcup hpiv Pr hε I hP v hH sJ iJ p hp eP e hAt A Bm Θo hD hne hvf m.choose h.1 h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 f hf0 hf Mz hFwd hpassR hce P₁ hP₁ hQ

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
