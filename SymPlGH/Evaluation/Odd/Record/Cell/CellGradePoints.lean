module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeProduct
public import SymPlGH.Evaluation.Odd.Record.PadReadPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The read points of the code of each probe at the cell commute (Lemmas 15.16 and 15.17)

Lemma 15.16 (the code of the maximal anchored expectation is spanned by its atoms),
Lemma 15.17 (the grade points of the codes).

* `cellGrade_ptMul_comm`: **two read points of the range of the code projection of a probe commute for the product
  of the code**: the padding reads the code as the COPY algebra of its atoms (`cellGradeE_iso_reads_*`,
  `cellGradeComp_reads_*`), whose points multiply entrywise (`PaddingPresentations.ptMul_comm_of_reads`).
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
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (ReadsL₂)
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

open scoped Notation.Pre Notation.actc Notation.ExtC RNatCell.Notation.SPad Notation.XoC RNatCell.Notation.PMul_PUnit₀
  Notation.DagW Notation.WdC Notation.Pb RNatCell.Notation.GCap RNatCell.Notation.GComp

variable (d : FineCodeData M.X S.charts.right S.charts.left)

open scoped RNatCell.Notation.GE RNatCell.Notation.At RNatCell.Notation.IF_IT_etc RNatCell.Notation.GMul
  RNatCell.Notation.SPadT

/-- **Two read points of the range of the code projection of a probe commute** for the product of its code. -/
theorem cellGrade_ptMul_comm (b : Bool) {x y : 𝟙_ _ ⟶ Pb ⊗ Pb}
    {X Y : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (SPadT).Xo}
    (hx : ReadsL₂ (PaddingPresentations.unit (SPad b).left_cancel (SPad b).right_cancel) (SPadT) x X)
    (hy : ReadsL₂ (PaddingPresentations.unit (SPad b).left_cancel (SPad b).right_cancel) (SPadT) y Y)
    (hxe : x ≫ (GE) b = x) (hye : y ≫ (GE) b = y) :
    ptMul ((GMul) b) x y = ptMul ((GMul) b) y x := by
  cases b with
  | false =>
    exact PaddingPresentations.ptMul_comm_of_reads (PaddingPresentations.tensor (SPad false) (SPad false))
      (SPad false).left_cancel (SPad false).right_cancel
      (At false).G (At false).iso_iso (At false).pairMul_iso (IF) (CF) hx hy hxe hye
  | true =>
    exact PaddingPresentations.ptMul_comm_of_reads (PaddingPresentations.tensor (SPad true) (SPad true))
      (SPad true).left_cancel (SPad true).right_cancel
      (At true).G (At true).iso_iso (At true).pairMul_iso (IT) (CT) hx hy hxe hye

end SymPlGH.Evaluation.Odd.Record
