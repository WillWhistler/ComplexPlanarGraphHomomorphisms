module

public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMovedPin
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMemberLandPins
public import SymPlGH.Evaluation.Odd.Record.HeadPinOutputLetter
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentUnitPinAgree
public import SymPlGH.Evaluation.Odd.Record.OldBlocksCommute
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSliceStar
public import SymPlGH.Util.LandApp
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentPinParts

/-!
# The column of the centre at the live pins of the pieces at the members is the output reading of the slices
(Lemmas 15.17 and 15.24)

Lemma 15.17 (the diagonal at the common reference), Lemma 15.24.

At a live piece of a member `e`, the head cut of the piece is `D^L_(i_L) D^R_(i_R) D^Z_x` with `vSel = (i_L, i_R)`.
Under every pin `t` twisted to these places the cut reader lies on the joint head block `P_t` of `t`
(`cellBent_pinSupport_head`), beside `L_e` since the twisted pins commute with left multiplications
(`kron_support_mul_right`). The column of the centre at `t` is the output reading of the slices on `P_t` through the
factor of the piece (`headPin_output_letter`), with no condition on the other pins
(`rnatBentLandOutputLeft_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

/-- **A pin part supported on a block stays supported beside a register factor commuting with the pin**:
`F L = L F` and `(F ⊗ (P ⊗ 1)) Θ = (F ⊗ 1) Θ` give `((F L) ⊗ (P ⊗ 1)) Θ = ((F L) ⊗ 1) Θ`. -/
theorem kron_support_mul_right {r Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (F L : Matrix r r ℂ) (P : Matrix Y₁ Y₁ ℂ)
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ)
    (hFL : F * L = L * F)
    (h : (F ⊗ₖ (P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * Θ = (F ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ) :
    ((F * L) ⊗ₖ (P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * Θ = ((F * L) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ := by
  have e : ∀ Xm : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ,
      (F * L) ⊗ₖ Xm = (L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * (F ⊗ₖ Xm) := fun Xm => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hFL]
  rw [e, e, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The joint head block of a pin read on the letter is its head pin block** (Lemma 15.17): the two old
codes cross literally, so `B^R_(r_R t_R) B^L_(r_L t_L) = B^L_(r_L t_L) B^R_(r_R t_R)`, which is `Q_t` on `l(L, −1)` and
`Ūᴴ Q_t Ū` on `l(R, 1)`. -/
theorem headPair_eq_headPinBlock (Y : RNatCell S C finite) {Lc : RNatSort → LeftOpenedCode S}
    (L : CrossLaws (cellCodes Y Lc)) (b : Fin 2) (t : oneSlotPt S) :
    (passageBlock ((pairFirstCarrier period (openedNewCodes (cellCodes Y Lc) L).V'
        (openedNewCodes (cellCodes Y Lc) L).W' b).pass (Sum.inl true)) (copiedPt S true) t.2 *
      passageBlock ((pairFirstCarrier period (openedNewCodes (cellCodes Y Lc) L).V'
        (openedNewCodes (cellCodes Y Lc) L).W' b).pass (Sum.inl false)) (copiedPt S false) t.1).submatrix
      (Prod.fst : Fin q × Unit → Fin q) (Prod.fst : Fin q × Unit → Fin q) =
    (headPinBlock Y b t).submatrix (Prod.fst : Fin q × Unit → Fin q) (Prod.fst : Fin q × Unit → Fin q) := by
  have hc := (FrobNewCodes.oldBlocks_comm (openedNewCodes (cellCodes Y Lc) L)
    (pairFirstCarrier period (openedNewCodes (cellCodes Y Lc) L).V' (openedNewCodes (cellCodes Y Lc) L).W' b)
    (copiedPt S false) t.1 (copiedPt S true) t.2).symm
  refine congrArg (fun Mx => Mx.submatrix (Prod.fst : Fin q × Unit → Fin q) (Prod.fst : Fin q × Unit → Fin q))
    (hc.trans ?_)
  match b with
  | 0 => exact (headBlocks_prod_zero L Y t).symm
  | 1 => exact (headBlocks_prod_one L Y Y.M (fun _ _ => rfl) t).symm

end RNatCell


open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.KWC Notation.FIC Notation.hFC
  Notation.HostC Notation.vSC Notation.σC

/-- Cancel the two casts at a coordinate of the centre code. -/
private theorem cancel_emb_cast {A B : Type} (h : A = B) (f : B → ℂ) (b : B) {v : ℂ}
    (p : v = f (cast h (cast h.symm b))) : v = f b := by
  cases h
  exact p

/-- Replace only the middle factor of the column, before specializing to the cell. -/
private theorem pin_column {I : Type} [Fintype I] {P Q A T R : Matrix I I ℂ}
    (h : P = Q) (hcol : A * Q * T = R) : A * P * T = R := by
  rw [h]
  exact hcol

open RNatCell in
set_option maxHeartbeats 8000000 in
/-- **The column of the centre at the live pins of the pieces at the members is the output reading of the slices**
(Lemmas 15.17 and 15.24): the cut reader under every pin twisted to the places `vSel` of a live piece lies on
the joint head block `P_t` of the pin beside `L_e`, and `A P_t σ_h' = (ξ Q(h', t)) A`. -/
theorem rnatBentLandOutputLeft_holds : RNatBentLandOutputLeft := by
  classical
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc e he b j ha hw
  have hflip := fun t o x => RNatCell.OwnCodes.copiedFlip hLc t o x
  have hRZ := hHZ hw
  have hob1 := hRZ.2.2.2 b (H.pieceEquiv b ⟨j.val, j.isLt⟩).2
  take_parts hob1 => iL hob2
  take_parts hob2 => iR hob3
  take_parts hob3 => x hcut
  have hrd := ResolvedChargedData.ExtendedReaders.HeadCuts.unitValC_refinedReader_slot H HL LR
    ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
    ((FIC).datum.slotMateEquiv_symm_pieceAt b j) j.isLt
  let eW := (RNatCell.cellPieceG (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))).symm.trans
    (RecordDatum.slotWordEquiv
      (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
        (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false))
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) (ResolvedChargedData.ExtendedReaders.cd (X := X) b))
  have hh : ∀ y₁ y₂, eW (y₁, y₂) = (y₁.1, y₂) := fun y₁ y₂ =>
    (ResolvedChargedData.ExtendedReaders.slotWordEquiv_wireSplitG (EbC)
      ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) y₁ y₂).trans rfl
  let f := Equiv.prodCongr (Equiv.refl (X.bendWireDatum (EbC) false).Reg) eW
  have hf : ∀ p, f p = (p.1, eW p.2) := fun _ => rfl
  have hΘ : RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)) =
      (ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) b iL iR *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf b)) (Sum.inr RNatSort.centre)
        (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
        (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
          ((RNatCell.zWordCode cell).a / (hadamardClassScale
            (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
          (RNatCell.zWordCode cell).eOf) b) x *
        X.legPairReader (E0C).srt (E0C).rs (E0C).img (E0C).act b (H.pieceEquiv b ⟨j.val, j.isLt⟩).1).submatrix f f := by
    unfold RNatCell.cellReaderCoords
    rw_shared hrd
    rw_shared hcut
    kernel_refl
  have hne : H.cut b (H.pieceEquiv b ⟨j.val, j.isLt⟩).2 ≠ 0 := by
    have hn := (bic_of% ha).data.copies_ne_zero (hAc e he) ((FIC).datum.smPieceAt b (some j)) (by kernel_exact ha)
    kernel_exact (cut_ne_zero_of_reader hΘ hcut hn)
  have hvs : (RNatCell.HeadsAtOpened.vSel cell H HL LR e ((FIC).datum.smPieceAt b (some j)) :
      (bic_of% ha).data.cw.vacua.V) = ((iL, iR) : (bic_of% ha).data.cw.vacua.V) :=
    (RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR e ((FIC).datum.smPieceAt b (some j))).symm.trans
      (RNatCell.HeadsAtOpened.vSel_eq hHA e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))
        ⟨b, (FIC).datum.slotOfOption b (some j)⟩
        ((congrArg (FIC).datum.slotMateEquiv.symm ((FIC).datum.slotOfPiece_pieceAt b (some j))).trans
          ((FIC).datum.slotMateEquiv_symm_pieceAt b j)) j.isLt
        (fun j' => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
          (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
            ((RNatCell.zWordCode cell).a / (hadamardClassScale
              (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
            (RNatCell.zWordCode cell).eOf) j') iL iR x hcut hne)
  have hH := RNatCell.centreH_eq cell (NC) (RNatCell.zWordCode cell) RNatSort.centre hZ
  have hemb : ∀ w (h' : (RNatCell.zWordCode cell).codeR.H),
      ((cellCodes cell Lc) RNatSort.centre).emb w (cast hH.symm h') =
        (RNatCell.zWordCode cell).embR (RNatCell.wordCastAt cell hw w) h' := fun w h' => by
    kernel_exact (cancel_emb_cast hH ((RNatCell.zWordCode cell).embR (RNatCell.wordCastAt cell hw w)) h'
      (RNatCell.leftOpenedCode_emb_eq cell hper Hz hLz hw hH w (cast hH.symm h')))
  have key : ∀ v, v = ((iL, iR) : (bic_of% ha).data.cw.vacua.V) →
      RNatCell.RootOutputLeftAt cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e
        ((bic_of% ha).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) v σC := by
    rintro v rfl
    unfold RNatCell.RootOutputLeftAt
    intro hu hv t
    refine kex% ((passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl true))
        (copiedPt S true) t.2 *
      passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl false))
        (copiedPt S false) t.1).submatrix Prod.fst Prod.fst) ?_ ?_
    · -- the cut reader under the twisted pin lies on the joint head block of the pin, beside `L_e`
      have hFh : (placeSlice (ResolvedChargedData.headAction (Dt := cellCodes cell Lc) (L := L) (copiedPt S) true b)
          t.2 * placeSlice (ResolvedChargedData.headAction (Dt := cellCodes cell Lc) (L := L) (copiedPt S) false b)
            t.1).submatrix eW eW =
          (passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl true)) (copiedPt S true) t.2 *
            passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl false))
              (copiedPt S false) t.1).submatrix Prod.fst Prod.fst ⊗ₖ (1 : Matrix _ _ ℂ) := by
        kernel_exact (pinHeads_kron
          ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl true))
          ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl false))
          (copiedPt S true) t.2 (copiedPt S false) t.1 eW Prod.fst (Equiv.refl _) hh)
      have hsh := RNatCell.cellBent_pinSupport_head R' X (copiedPt_flips cell.M) hflip b (iL, iR) t f eW hf
        (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf b)) (Sum.inr RNatSort.centre)
          (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
          (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
            ((RNatCell.zWordCode cell).a / (hadamardClassScale
              (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
            (RNatCell.zWordCode cell).eOf) b) x *
          X.legPairReader (E0C).srt (E0C).rs (E0C).img (E0C).act b (H.pieceEquiv b ⟨j.val, j.isLt⟩).1)
      have hΘa := hΘ.trans (congrArg (fun m => Matrix.submatrix m f f)
        (Matrix.mul_assoc (ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) b iL iR) _ _))
      have hF := pinSupport_of_parts (RNatCell.cellBent_twistedPin_images cell (NC) R' X (EbC) (iL, iR) t)
        hΘa hFh hsh
      kernel_exact (kron_support_mul_right _ _ _ _
        (RecordDatum.twisted_frobRight_comm_leftMulC (X.bendWireDatum_laws (EbC) false) (Cd.compMul R'.ι)
          (fun i ab => X.emb_mul_eq i ab.1 ab.2) (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').laws
          ((RNatCell.bentCellOrbit cell (NC) R' X (EbC)).shift (iL, iR)) e
          ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
            pairPinCol cell.O.res (RNatCell.cellPairEquiv cell t))) hF)
    · -- the column at `t` is the output reading of the slices on the joint head block, through the factor
      intro h'
      have hA := (bic_of% ha).data.cellPieceA_pieceAt rfl b (some j)
      have hag := RNatCell.headPin_output_letter cell (NC) R' X (EbC) (RNatCell.cupWire_actual cell) hv hu
        cell.M t hw ((NC).family.code (Sum.inr RNatSort.centre)) ((cellCodes cell Lc) RNatSort.centre).emb
        (fun h' => cast hH.symm h') hemb b ((bic_of% ha).data.cellPieceA ((FIC).datum.smPieceAt b (some j))) hA h'
      kernel_exact (pin_column (RNatCell.headPair_eq_headPinBlock cell L b t) hag)
  kernel_exact key _ hvs

end SymPlGH.Evaluation.Odd.Record
