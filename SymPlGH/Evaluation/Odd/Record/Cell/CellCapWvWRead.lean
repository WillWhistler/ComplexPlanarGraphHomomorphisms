module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the evaluation `Wᵛ W → 𝟙` of the wire at the cell (Lemma 15.17, the reader bends)

Lemma 15.17 (the coordinate copairing and the reader bends), Section 15 (the genuine
dual `Wᵛ`, its evaluation the adjoint of the genuine cup).

At the cell of a support pair (`RNatCell`), the evaluation `Wᵛ W → 𝟙` of the wire is the adjoint of the cup
`cellCupW`; it reads at every pair of outer points as the coordinate pairing `δ_(a,a') δ_(y,y')`
(`pairReadAll_cellCapWvW`), from the reading of the cup (`pairReadAll_cellCupW`) and of adjoints
(`cellLastRead_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CRY Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.EDagY Notation.EActY
  Notation.BBY Notation.FVY_UY Notation.FVdY_EvY Notation.JRY

/-- **The evaluation `Wᵛ W → 𝟙` of the wire of the cell reads at every point pair as the coordinate pairing**
(Lemma 15.17, the reader bends): the evaluation is the adjoint of the cup `𝟙 → Wᵛ W`, so at the point pairs `a'`, `a`
and the coordinates `y` of `Wᵛ` and `y'` of `W` it reads `δ_(a,a') δ_(y,y')`. -/
theorem pairReadAll_cellCapWvW (a a' : oneSlotPt S) (y y' : Fin q) :
    pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCupW Y)) (a', ())
      (a, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl true))
        (FreeMonoidalCategory.of (Sum.inl false))).symm ((y, ()), (y', ()))) =
      if a = a' ∧ y = y' then 1 else 0 := by
  have hg : (cellCupW Y).hom ∈ (EActY).actual := (ExtCY).cup_actual
  have e := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg
  have h1 : pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCupW Y)) =
      (pairReadAll Y (cellCupW Y))ᴴ := by
    exact (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e).trans
      (Matrix.conjTranspose_submatrix _ _ _).symm
  rw [h1, Matrix.conjTranspose_apply, pairReadAll_cellCupW]
  split_ifs <;> simp

end RNatCell

end SymPlGH.Evaluation.Odd.Record
