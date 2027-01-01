module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightBlockAtSlot
public import SymPlGH.Evaluation.Odd.Record.LandOfForwardSlots
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreWeightAtPin
public import SymPlGH.Evaluation.Odd.Record.PinReferenceRow
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCopyOver
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightBlockTotal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A right block lands on the copy of a member reader from the forward comparison at the slot (Lemma 15.17)

See Lemma 15.17.

With the carried images of the right blocks of a copy over the field (`RNatCell.cellBent_carried_over`), the
middle data of the blocks, the pinned right blocks at the slot of the block and the forward comparison of the centre
with the comparison code, some right block fixes the copy of a member reader
(`RNatCell.cellBent_rightLand_of_forward`).
-/

@[expose] public section

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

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
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.HB Notation.wT Notation.jk Notation.Fs Notation.Bc Notation.Cc Notation.Y1 Notation.Y2_Y12 Notation.αv_βv_etc
  Notation.PhiV Notation.yE_RCo Notation.x2 Notation.S0L Notation.Bv

open SymPlGH.Even.Record (actionReader)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A right block lands on the copy of a member reader from the forward comparison at the slot**
(Lemma 15.17): the combined right landing (`CellBentData.land_of_forward_slots`) at the vacuum `v`,
with the blocks of the
carried right operators, their middle data, the pinned right blocks at the moved slot and the forward comparison. -/
theorem cellBent_rightLand_of_forward (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (I : CellBentData Y Np R' X E) (hP : ∀ l, (N.family.code l).P = 1)
    (v : (CuI).vacua.V) [Fintype ((CuI).vacua.ι v)]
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
    (a : ℂ)
    (hB : ∑ i, X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
        (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW]))) =
      a • ((αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs (oneSlotRefPt S)) * βv) ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ)))
    (h0 : RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (∑ i, X.L.complexEmbedding (cellTurnedScale Y X) •
        (Rb).unitValC (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW])))) *
        (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo) = ((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo)
    (h1 : ∀ k, RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (∑ i, X.L.complexEmbedding
        (cellTurnedScale Y X) • (Rb).unitValC (lawsb) (RecordDatum.ocomp (lawsb)
          (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW])))) *
        ((RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo)) = (RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo))
    (hid : ∀ k, (RCo k) * ((RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo)) =
      (RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo))
    (hsum : ∑ k, (RCo k) * (((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo) = ((Rb).leftMulC e ⊗ₖ (A ⊗ₖ Bm)) * Θo)
    (hcomm : ∀ G ∈ (Rb).refAlgebra (lawsb),
      RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (∑ i, X.L.complexEmbedding (cellTurnedScale Y X) •
        (Rb).unitValC (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
          (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW])))) *
          (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) =
        (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW])
          (∑ i, X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
            (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
              (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW])))) ∧
      ∀ k, (RCo k) * (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) = (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * (RCo k))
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
  have hv := fun k => (cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB
    hNC hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)).2
  have htf := cellBent_carried_over Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS hNX
    hcup hpiv Pr hε v hH hvf
  have hho := RecordDatum.pin_reference_row (lawsb) ((Ob).shift v)
    (fun r => Fs r) (oneSlotRefPt S) (cellPinFactor_mul Y N R' (oneSlotRefPt S))
  refine I.land_of_forward_slots (ι := (CuI).vacua.ι v) dW sJ (Sum.inr zs) iJ (fun k => k) hP p hp eP
    (fun r => αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs r) * βv)
    (oneSlotRefPt S) a
    (fun i => X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
      (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
        (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW]))))
    e hAt (A ⊗ₖ Bm) Θo hho hB hD hne hvf htf h0 h1 hid hsum hcomm ?_
  intro k _
  have hmv := cellBent_rightBlock_at_slot Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC v k hH
    (hpassR k) (hce k) P₁ hP₁
  refine ⟨f, fun z t => ∑ b, (wv) ((Equiv.cast (centreH_eq Y N (zWordCode Y) zs hZ).symm).symm z, b) •
      (X.L.complexEmbedding (cellTurnedScale Y X) • (P₁ t * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) t))),
    Mz, hf0, hf, (hv k).symm.trans hmv, ?_, hFwd⟩
  intro z
  have hh := centre_weight_at_pin Y N R' (zWordCode Y) zs hZ X hF (cellBlockRoot Y X)
    (X.L.complexEmbedding (cellTurnedScale Y X))
    (fun b => P₁ (oneSlotRefPt S) * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) (oneSlotRefPt S)))
    (fun b => Mz (Equiv.cast (centreH_eq Y N (zWordCode Y) zs hZ).symm b)) hQ z
  refine hh.trans (Finset.sum_congr rfl ?_)
  intro u _
  exact congrArg (fun a => (N.family.code (Sum.inr zs)).cup z u • Mz a)
    ((Equiv.cast (centreH_eq Y N (zWordCode Y) zs hZ).symm).apply_symm_apply u)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
