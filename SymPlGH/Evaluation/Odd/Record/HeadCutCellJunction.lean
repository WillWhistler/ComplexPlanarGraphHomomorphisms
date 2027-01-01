module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPairRight
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The head cut of the copied points at the cell is the junction cut of the pins past `Wᵛ` (Lemma 15.17)

Lemma 15.17.

At the cell, the first carrier of the pair of the first fused letter passes an outer code as the carrier `W_(N−1)` of
`l(L, −1)` (`jPairFirst_pass_inl`), and the passage of the pins of the cell past `Wᵛ` is the passage of the one-slot
algebra through `W_(N−1)` (`cellPairPassMat_letter_true`). So the block of the pins from `s` to `t` past `Wᵛ` is the
product of the blocks of the two outer codes (`cellWvPinBlock_eq_blocks`), and the head cut of the copied points at a
head pair `(hL, hR)` is the junction cut `B_(t₀ (hL, hR)) ⊗ 1` of the copied point pair `t₀`
(`headCut_eq_cellWvPinBlock`).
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


/-- **The block of the pins past `Wᵛ` is the product of the blocks of the two outer codes** through `W_(N−1)`. -/
theorem cellWvPinBlock_eq_blocks (t s : oneSlotPt S) :
    cellWvPinBlock Y t s = passageBlock ((S.W (period - 1)).pass false) t.1 s.1 *
      passageBlock ((S.W (period - 1)).pass true) t.2 s.2 := by
  have e := cellPairPassMat_letter_true Y
  ext a b
  change cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl true))
      ((cellWireLetterEquiv Y true).symm a, t) (s, (cellWireLetterEquiv Y true).symm b) = _
  rw [e]
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.apply_symm_apply]
  exact congrFun (congrFun (passageBlock_successiveCablePassage ((S.W (period - 1)).pass false)
    ((S.W (period - 1)).pass true) t.1 s.1 t.2 s.2) a) b

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The head cut of the copied points at the cell is the junction cut of the pins past `Wᵛ`**
(Lemma 15.17): `B^L_(t₀ hL) B^R_(t₀ hR) ⊗ 1 = B_(t₀ (hL, hR)) ⊗ 1` on the pair of the first fused letter. -/
theorem headCut_eq_cellWvPinBlock (hL : S.outer.X false) (hR : S.outer.X true) :
    placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) hL *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) hR =
      cellWvPinBlock Y (cellPairPt S) (hL, hR) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have eo : ∀ (o : Bool) h, placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 0) h =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl o)) (copiedPt S o) h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
    fun o h => placeSlice_copyRowAction _ _ _
  have ep : ∀ o : Bool, (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
      (Sum.inl o) = (S.W (period - 1)).pass o := fun o =>
    (jPairFirst_pass_inl L o).trans (congrArg (fun P => P.pass o) (chargedDCarrier_dletter_false_negOne S))
  rw [eo false hL, eo true hR, ← mul_kronecker_mul, Matrix.one_mul, ep false, ep true,
    cellWvPinBlock_eq_blocks Y]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
