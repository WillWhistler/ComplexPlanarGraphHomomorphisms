module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The presentations of the matching cut read the product and the unit of each probe (Section 15)

Lemma 15.16 (the padding of the matching cut restricts that of each shore), Lemma 15.16 (the free presentations of the
cut probe, letter by letter).

* `cellPadJ_mul_reads_false`, `_true`, `cellPadJ_unit_reads_false`, `_true`: **the presentations with the pads of the
  matching cut read the product and the unit of each probe as the COPY product and the column of ones**, through the
  identity `cellPadX` of the coordinates of the two presentations: the restriction (`readsL₂_of_restrictsL`) of the
  readings at the padding of the shore (`cellPadS_mul_reads_false`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (ReadsL₂ readsL₂_of_restrictsL restrictsL_tensor
  restrictsL_unit)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre Notation.actc Notation.PJ RNatCell.Notation.SPad Notation.XoC Notation.PX RNatCell.Notation.IMw
  RNatCell.Notation.IHw RNatCell.Notation.PMul_PUnit₀

/-- **The presentations of the matching cut read the product of each probe as the COPY product** (Lemma 15.16): the
restriction of the reading at the padding of the shore, through the identity `cellPadX` of the coordinates. -/
theorem cellPadJ_mul_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (PJ false) (PJ false)) (PJ false) ((PMul) false)
      (((PX) false ⊗ₘ (PX) false) ≫
        Coord.ofMat (X := XoC false ⊗ XoC false) (Y := XoC false) (coordinateCopy (C := (XoC false).ι))ᴴ ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) false)) :=
  readsL₂_of_restrictsL
    (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (restrictsL_tensor
      (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        false)
      (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        false))
    (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false)
    (cellPadS_mul_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The presentations of the matching cut read the product of the mirror probe as the COPY product.** -/
theorem cellPadJ_mul_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (PJ true) (PJ true)) (PJ true) ((PMul) true)
      (((PX) true ⊗ₘ (PX) true) ≫
        Coord.ofMat (X := XoC true ⊗ XoC true) (Y := XoC true) (coordinateCopy (C := (XoC true).ι))ᴴ ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) true)) :=
  readsL₂_of_restrictsL
    (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (restrictsL_tensor
      (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        true)
      (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        true))
    (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true)
    (cellPadS_mul_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The presentations of the matching cut read the unit of each probe as the column of ones** (Lemma 15.16), through
the identity `cellPadX` of the coordinates. -/
theorem cellPadJ_unit_reads_false :
    ReadsL₂ (PaddingPresentations.unit (PJ false).left_cancel (PJ false).right_cancel) (PJ false) ((PUnit₀) false)
      (𝟙 (PaddingPresentations.unit (PJ false).left_cancel (PJ false).right_cancel).Xo ≫
        Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := XoC false) (onesCol (XoC false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) false)) := by
  have hx := restrictsL_unit (κ := BimCat.wordCoordReading (ReadWords.extRead (actc) (Pre).toShores.read))
    (SPad false).left_cancel (SPad false).right_cancel (PJ false).left_cancel (PJ false).right_cancel
    ((IMw) false) ((IHw) false)
  have h := readsL₂_of_restrictsL
    (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false) hx
    (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false)
    (cellPadS_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  exact h

/-- **The presentations of the matching cut read the unit of the mirror probe as the column of ones.** -/
theorem cellPadJ_unit_reads_true :
    ReadsL₂ (PaddingPresentations.unit (PJ true).left_cancel (PJ true).right_cancel) (PJ true) ((PUnit₀) true)
      (𝟙 (PaddingPresentations.unit (PJ true).left_cancel (PJ true).right_cancel).Xo ≫
        Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := XoC true) (onesCol (XoC true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) true)) := by
  have hx := restrictsL_unit (κ := BimCat.wordCoordReading (ReadWords.extRead (actc) (Pre).toShores.read))
    (SPad true).left_cancel (SPad true).right_cancel (PJ true).left_cancel (PJ true).right_cancel
    ((IMw) true) ((IHw) true)
  have h := readsL₂_of_restrictsL
    (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true) hx
    (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true)
    (cellPadS_unit_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  exact h

end SymPlGH.Evaluation.Odd.Record
