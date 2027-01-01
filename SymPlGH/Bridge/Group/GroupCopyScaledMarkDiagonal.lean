module

public import SymPlGH.Bridge.Group.GroupCopyCableShuffleFromSwap
public import SymPlGH.Bridge.Group.GroupCopyMarkDiagonalActual

/-!
# Scalar-aware copied-mark diagonal

A physical cable copy may carry a known nonzero scalar. Closing it
against an actual mark effect therefore gives that scalar times the
desired diagonal. Zero mark entries and zero cable width are retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

private theorem copiedMark_copyAssignment
    (width : ℕ) (row column middle : Fin width → Domain d) :
    Fin.append column
        (Fin.append (row ∘ Fin.revPerm)
          (middle ∘ Fin.revPerm)) =
      rectangularOperatorAssignment width (width + width)
        (Fin.append middle row) column := by
  unfold rectangularOperatorAssignment
  congr 1
  funext index
  have h := Fin.append_rev middle row index
  simpa [Function.comp_def, Fin.revPerm_apply] using h.symm

private theorem copiedMark_copyCondition
    (width : ℕ) (row column middle : Fin width → Domain d) :
    Fin.append middle row = Fin.append column column ↔
      row = middle ∧ middle = column := by
  constructor
  · intro h
    have hfirst : middle = column := by
      funext index
      have := congrFun h (Fin.castAdd width index)
      simpa using this
    have hsecond : row = column := by
      funext index
      have := congrFun h (Fin.natAdd width index)
      change Fin.append middle row (Fin.natAdd width index) =
        Fin.append column column (Fin.natAdd width index) at this
      rw [Fin.append_right, Fin.append_right] at this
      exact this
    exact ⟨hsecond.trans hfirst.symm, hfirst⟩
  · rintro ⟨hfirst, hsecond⟩
    subst row
    subst middle
    rfl

/-- A physical grouped copy's matrix equation gives the exact
boundary-order table needed by copied-mark middle folding. -/
theorem actualGroupedCableCopyCode_evaluate {width : ℕ}
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width)
    (row column middle : Fin width → Domain d) :
    (actualGroupedCableCopyCode palette one shuffle).evaluate
      (Fin.append column
        (Fin.append (row ∘ Fin.revPerm)
          (middle ∘ Fin.revPerm))) =
      (if row = middle then
        (shuffle.scalar : F) * (one.scalar : F) ^ width else 0) *
        (if middle = column then 1 else 0) := by
  rw [copiedMark_copyAssignment]
  change (actualGroupedCableCopyCode palette one shuffle).rectangularOperatorMatrix
    (Fin.append middle row) column = _
  rw [actualGroupedCableCopyCode_matrix]
  simp only [copiedMark_copyCondition]
  by_cases hrow : row = middle <;>
    by_cases hmiddle : middle = column <;>
      simp [hrow, hmiddle]

/-- An actual copied-mark seed with a known nonzero global factor.
Its mark table may contain zeros at arbitrary cable arity. -/
structure ActualCopiedMarkDiagonalScaled
    (palette : Palette F d) {arity : ℕ}
    (mark : (Fin arity → Domain d) → F) where
  actual : ActualPaletteFixedWidthOperator palette arity
  scalar : Fˣ
  matrix_scaled : actual.val.operatorMatrix =
    (scalar : F) • Matrix.diagonal mark

/-- Closing the grouped physical copy against a real mark effect
retains the product of the strand and route scalars. -/
def ActualCopiedMarkDiagonalScaled.ofGroupedCableCopyAndMark
    {palette : Palette F d} {width : ℕ}
    {mark : (Fin width → Domain d) → F}
    (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width)
    (effect : ActualMarkEffect palette mark) :
    ActualCopiedMarkDiagonalScaled palette mark where
  actual := ⟨copiedMarkDiagonalGadget width
      (actualGroupedCableCopyCode palette one shuffle) effect.code,
    copiedMarkDiagonalGadget_actual palette width
      (actualGroupedCableCopyCode palette one shuffle) effect.code
      (actualGroupedCableCopyCode_actual palette one shuffle)
      effect.actual⟩
  scalar := shuffle.scalar * one.scalar ^ width
  matrix_scaled :=
    copiedMarkDiagonalGadget_matrix_scaled width
      (actualGroupedCableCopyCode palette one shuffle) effect.code mark
      ((shuffle.scalar : F) * (one.scalar : F) ^ width)
      (actualGroupedCableCopyCode_evaluate palette one shuffle)
      effect.table

/-- One-strand copying, an actual constant-weight crossing, and an
actual mark produce a scaled physical diagonal. The route length and
chosen generator-size bound remain explicit. -/
theorem exists_actualCopiedMarkDiagonalScaled_of_oneStrand_and_swap
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (swapScalar : Fˣ)
    (hswap : weightedSwapMatrix (fun _ _ => (swapScalar : F)) ∈
      actualRectangularValues palette 2 2)
    {width : ℕ} {mark : (Fin width → Domain d) → F}
    (effect : ActualMarkEffect palette mark) :
    ∃ seed : ActualCopiedMarkDiagonalScaled palette mark,
      ∃ wordLength generatorBound : ℕ,
        seed.scalar = swapScalar ^ wordLength *
          one.scalar ^ width ∧
        wordLength ≤ (width + width) *
          (2 * (width + width) + 1) ∧
        seed.actual.val.itemCount ≤
          width * one.code.itemCount +
            4 * (width + width) +
              wordLength * generatorBound + effect.code.itemCount := by
  obtain ⟨shuffle, wordLength, generatorBound,
      hlength, hscalar, hsize⟩ :=
    exists_actualCableCopyShuffle palette swapScalar hswap width
  refine ⟨ActualCopiedMarkDiagonalScaled.ofGroupedCableCopyAndMark
      one shuffle effect,
    wordLength, generatorBound, ?_, hlength, ?_⟩
  ·
      change shuffle.scalar * one.scalar ^ width = _
      rw [hscalar]
  · change (copiedMarkDiagonalGadget width
      (actualGroupedCableCopyCode palette one shuffle)
      effect.code).itemCount ≤ _
    have hfold := copiedMarkDiagonalGadget_itemCount_le width
      (actualGroupedCableCopyCode palette one shuffle) effect.code
    have hcopy := actualGroupedCableCopyCode_itemCount_le
      palette one shuffle
    omega

/-- A listed right-palette mark is an actual effect, even if its
table has zeros. -/
noncomputable def ActualCopiedMarkDiagonalScaled.ofRightPaletteCorolla
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (index : Fin palette.right.length)
    (shuffle : ActualCableCopyShuffle palette
      (palette.right.get index).arity) :
    ActualCopiedMarkDiagonalScaled palette
      (palette.right.get index).table :=
  ActualCopiedMarkDiagonalScaled.ofGroupedCableCopyAndMark one shuffle
    (ActualMarkEffect.ofRightPaletteCorolla palette index)

end SymPlGH.Bridge
