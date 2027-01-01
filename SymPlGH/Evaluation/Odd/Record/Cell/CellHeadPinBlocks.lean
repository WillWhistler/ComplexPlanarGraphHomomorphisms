module

public import SymPlGH.Evaluation.Odd.Record.HeadCutCellJunction
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The joint head block of the copied points at the first fused letter is the head pin block (Lemma 15.17)

Lemma 15.17.

At the first fused letter the head slices of the two outer codes at the copied points are `B^L_(hL) ⊗ 1` and
`B^R_(hR) ⊗ 1` (`placeSlice_copyRowAction`); they commute (`headSlices_comm`) and their product is the junction cut
`cellWvPinBlock (hL, hR) ⊗ 1` (`headCut_eq_cellWvPinBlock`). So the joint head block `B^R_(hR) B^L_(hL)` is the head
pin block of the pin `(hL, hR)` (`RNatCell.headBlock_zero_eq_headPinBlock`). At the second fused letter the blocks are
those of the first conjugated by the unitary `Ū` of the grade of `l(R, 1)` (`pairOneFirst_block`), so the joint head
block is `Ūᴴ Q_t Ū`, the head pin block there (`RNatCell.headBlock_one_eq_headPinBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY


/-- A matrix beside the identity of a nonempty factor determines the matrix. -/
theorem kron_one_cancel_fun {n Z : Type} [Fintype n] [DecidableEq n] [Fintype Z] [DecidableEq Z] (z : n → Z)
    {A B : Matrix n n ℂ} (h : A ⊗ₖ (1 : Matrix Z Z ℂ) = B ⊗ₖ (1 : Matrix Z Z ℂ)) : A = B := by
  ext a b
  have e := congrFun (congrFun h (a, z a)) (b, z a)
  simpa [Matrix.kroneckerMap_apply] using e

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The joint head block of the copied points at the first fused letter is the head pin block**
(Lemma 15.17): `B^R_(t_R) B^L_(t_L) = Q_t`. -/
theorem headBlock_zero_eq_headPinBlock (flips : ∀ s, S.outer.PointFlips s (copiedPt S s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0) (t : oneSlotPt S) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl true))
        (copiedPt S true) t.2 *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl false)) (copiedPt S false) t.1 =
    headPinBlock Y 0 t := by
  have hc := ResolvedChargedData.headSlices_comm (Dt := Dt) (L := L) (copiedPt S) flips hflip 0 t.1 t.2
  have hj := headCut_eq_cellWvPinBlock Y L t.1 t.2
  rw [hc] at hj
  erw [placeSlice_copyRowAction, placeSlice_copyRowAction] at hj
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hj
  obtain ⟨tL, tR⟩ := t
  exact kron_one_cancel_fun (fun a : Fin q => (a, ())) hj

/-- **The joint head block of the copied points at the second fused letter is the head pin block**
(Lemma 15.17): `B^R_(t_R) B^L_(t_L) = Ūᴴ Q_t Ū`. -/
theorem headBlock_one_eq_headPinBlock (flips : ∀ s, S.outer.PointFlips s (copiedPt S s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (t : oneSlotPt S) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass (Sum.inl true))
        (copiedPt S true) t.2 *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inl false)) (copiedPt S false) t.1 =
    headPinBlock Y 1 t := by
  have e : ∀ o, (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inl o) =
      (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl o) :=
    fun o => (headSel_pass_inl L o).trans (jPairFirst_pass_inl L o).symm
  have h0 := headBlock_zero_eq_headPinBlock Y L flips hflip t
  have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
  rw [pairOneFirst_block L Y.M hV (Sum.inl true) (copiedPt S true) t.2,
    pairOneFirst_block L Y.M hV (Sum.inl false) (copiedPt S false) t.1, e true, e false]
  calc _ = (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)))ᴴ *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inl true)) (copiedPt S true) t.2 *
          (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
            (Charged.isKeptD_one period true)) *
          (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
            (Charged.isKeptD_one period true)))ᴴ) *
          passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl false)) (copiedPt S false) t.1) *
        srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU, Matrix.mul_one, h0]
      rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
