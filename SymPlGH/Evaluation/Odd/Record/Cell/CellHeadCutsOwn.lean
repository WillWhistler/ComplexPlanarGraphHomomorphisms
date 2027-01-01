module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameFactsRefined
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copied points cross the codes of the cell literally; the head cuts at the cell (Section 15)

See Section 15.

The mixed point flips of a new code (the fields `flipL`, `flipR`) say that the passage of an outer code through the
code carries the reference point beside the projection of the code to the projection beside the reference point. For
a code whose projection is the identity, the blocks of the passage at the input of the copied point are therefore
`[x = x₀]` (`OpenedCode.copiedFlip_of_P_one`). The codes of a cell are given on the ranges of their words, so their
projections are the identity, and the copied points cross every code of the cell literally, the comparison codes
included (`RNatCell.OwnCodes.copiedFlip`). This is the premise `hflip` of the head cuts at the cell, which therefore
hold at the codes of the cell from the action by the legs of a chart alone (`RNatCell.cellHeadCutsOwn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

/-- **A flip of a reference point beside the identity in block form**: if a carrier operator carries the reference
point `r` beside the identity to the identity beside `r`, its blocks at the input `r` are `[x = r]`. -/
theorem passageBlock_of_flip_one {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    (Mx : Matrix (H × O) (O × H) ℂ) (r : O)
    (h : Mx * (Matrix.single r () (1 : ℂ) ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ Matrix.single r () (1 : ℂ)).submatrix id (Equiv.prodComm _ _)) (x : O) :
    passageBlock Mx x r = if x = r then 1 else 0 := by
  ext h₁ h₂
  have e := congrFun (congrFun h (h₁, x)) ((), h₂)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at e
  · simp only [kroneckerMap_apply, Matrix.single_apply_same, Matrix.submatrix_apply, id,
      Equiv.prodComm_apply, Prod.swap, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    simp only [passageBlock]
    rw [e]
    by_cases hx : x = r
    · subst hx
      simp [Matrix.single_apply_same, Matrix.one_apply]
    · simp [hx, Matrix.single_apply_of_ne, Ne.symm hx]
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro hm
    exact absurd (Finset.mem_univ _) hm

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A point crossing a code with identity projection literally** (for Lemma 15.17): if the projection of a
new code is the identity, its mixed point flips give the blocks `[x = x₀]` of the passage of each outer code through
the code at the input of the copied point `x₀`. -/
theorem OpenedCode.copiedFlip_of_P_one (O : OpenedCode S) (hP : O.code.P = 1) (o : Bool) (x : S.outer.X o) :
    passageBlock (oldMix S O.code O.word O.emb o) x (copiedPt S o) = if x = copiedPt S o then 1 else 0 := by
  cases o
  · have h := O.flipL
    rw [hP] at h
    exact passageBlock_of_flip_one _ _ h x
  · have h := O.flipR
    rw [hP] at h
    exact passageBlock_of_flip_one _ _ h x

namespace RNatCell

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The codes of a cell have identity projections**: they are given on the ranges of their words. -/
theorem OwnCodes.code_P {cell : RNatCell S C finite} {Lc : RNatSort → LeftOpenedCode S} (h : cell.OwnCodes Lc)
    (t : RNatSort) : (Lc t).code.P = 1 := by
  obtain ⟨hper, Hg, Hz, comp, kc, Dd, -, rfl⟩ := h
  cases t <;> rfl

/-- **The copied points cross the codes of the cell literally** (Section 15): at every sort,
the comparison codes included, the blocks of the passage of each outer code through the code at the input of the
copied point are `[x = x₀]`. -/
theorem OwnCodes.copiedFlip {cell : RNatCell S C finite} {Lc : RNatSort → LeftOpenedCode S} (h : cell.OwnCodes Lc)
    (t : RNatSort) (o : Bool) (x : S.outer.X o) :
    passageBlock (oldMix S (cellCodes cell Lc t).code (cellCodes cell Lc t).word (cellCodes cell Lc t).emb o) x
      (copiedPt S o) = if x = copiedPt S o then 1 else 0 :=
  OpenedCode.copiedFlip_of_P_one (cellCodes cell Lc t) (h.code_P t) o x

variable (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
