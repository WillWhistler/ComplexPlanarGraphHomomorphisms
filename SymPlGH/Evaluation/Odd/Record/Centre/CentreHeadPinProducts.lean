module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostHeadSpan

/-!
# The head pin blocks of the cell as products of the copied-row blocks of the two old codes (Section 15)

See Section 15.

The junction block of a pin `p = (p_L, p_R)` through `Wᵛ` at the copied point pair is the product of the blocks of the
two old codes, `Q_p = B^L_(r_L p_L) B^R_(r_R p_R)` (`RNatCell.cellWvPinBlock_eq_copiedRows`), the cable of the two
outer passages. The head letter of the first fused letter passes the old codes as `Wᵛ`, and that of the second as `Wᵛ`
read along the unitary `Ū` of its grade, so the head pin blocks `Q_p` and `Ūᴴ Q_p Ū` are the products of the
copied-row blocks of the two old codes through the head letter (`RNatCell.headBlocks_prod_zero`,
`RNatCell.headBlocks_prod_one`). Hence head actions of the centre by multiples of the head pin blocks are combinations
of these products (`RNatCell.centreHead_hA`): the premise `hA` of `centreHostAction_slice_headSpan`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The junction block of a pin is the product of the copied-row blocks of the two old codes** through `Wᵛ`. -/
theorem cellWvPinBlock_eq_copiedRows (Y : RNatCell S C finite) (t s : oneSlotPt S) :
    cellWvPinBlock Y t s =
      passageBlock ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass false) t.1 s.1 *
        passageBlock ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass true)
          t.2 s.2 := by
  have e : cellWvPinBlock Y t s =
      passageBlock (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))) t s := by
    ext i j
    have h := congrFun (congrFun (cellPairPassMat_letter Y true) ((cellWireLetterEquiv Y true).symm i, t))
      (s, (cellWireLetterEquiv Y true).symm j)
    simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
    exact h
  rw [e]
  rfl

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The head pin block of the first fused letter is the product of the copied-row blocks of the old codes through
its head letter.** -/
theorem headBlocks_prod_zero (Y : RNatCell S C finite) (p : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) p =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inl false)) (copiedPt S false) p.1 *
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inl true)) (copiedPt S true) p.2 := by
  rw [cellWvPinBlock_eq_copiedRows, jPairFirst_pass_inl L false, jPairFirst_pass_inl L true]
  rfl

/-- **The head pin block of the second fused letter is the product of the copied-row blocks of the old codes through
its head letter**: `Ūᴴ Q_p Ū`, with `Ū` the unitary of the grade of `l(R, 1)`. -/
theorem headBlocks_prod_one (Y : RNatCell S C finite) (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (p : oneSlotPt S) :
    (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
        (Charged.isKeptD_one period true)))ᴴ * cellWvPinBlock Y (cellPairPt S) p *
        srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)) =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inl false)) (copiedPt S false) p.1 *
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inl true)) (copiedPt S true) p.2 := by
  rw [pairOneFirst_block L M hV (Sum.inl false) (copiedPt S false) p.1,
    pairOneFirst_block L M hV (Sum.inl true) (copiedPt S true) p.2, headSel_pass_inl L false,
    headSel_pass_inl L true, cellWvPinBlock_eq_copiedRows]
  have hU := srcMat_unitary M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (srcMat D _) (srcMat D _)ᴴ, hU, Matrix.one_mul]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
