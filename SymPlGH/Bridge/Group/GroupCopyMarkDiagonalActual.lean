module

public import SymPlGH.Bridge.Palette.PaletteCopiedMarkMiddleFold
public import SymPlGH.Bridge.Group.GroupCopyMarkDiagonalSeed

/-!
# Physical copied-mark diagonal

An actual copied cable and an actual right-shore mark effect are closed
along one copied output block. The physical middle fold is independent of
the mark's entries, including zeros. This module checks the exact matrix
of the resulting planar palette gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

/-- The restored boundary assignment consists of the input, the
surviving reversed output, the contracted reversed output, and the mark
input in that numeric order. -/
private theorem copiedMark_flat_assignment (width : ℕ)
    (row column middle : Fin width → Domain d) :
    (fun index : Fin
      ((width + (width + width)) + (width + 0)) =>
      flatMiddleAssignment (width + width) 0 width
        (rectangularOperatorAssignment width width row column ∘
          Fin.cast (by omega)) middle
        (Fin.cast (by omega) index)) =
      Fin.append
        (Fin.append column
          (Fin.append (row ∘ Fin.revPerm)
            (middle ∘ Fin.revPerm)))
        (middle ∘ Fin.cast (by omega)) := by
  funext index
  refine Fin.addCases (fun first => ?_) (fun last => ?_) index
  · refine Fin.addCases (fun input => ?_) (fun output => ?_) first
    · simp only [Fin.append_left]
      have hfirst : input.val < width + width := by omega
      simp [flatMiddleAssignment, rectangularOperatorAssignment,
        hfirst, Fin.castAdd]
      have hindex : (⟨input.val, by omega⟩ : Fin (width + width)) =
          Fin.castAdd width input := by apply Fin.ext; rfl
      rw [hindex, Fin.append_left]
    · refine Fin.addCases (fun retained => ?_)
        (fun contracted => ?_) output
      · have hfirst : width + retained.val < width + width := by
          have hb := retained.isLt
          omega
        simp only [Fin.append_left, Fin.append_right]
        simp [flatMiddleAssignment, rectangularOperatorAssignment,
          hfirst, Fin.natAdd]
        have hindex :
            (⟨width + retained.val, by omega⟩ : Fin (width + width)) =
              Fin.natAdd width retained := by apply Fin.ext; rfl
        rw [hindex, Fin.append_right]
        rfl
      · have hfirst : ¬ width + (width + contracted.val) <
            width + width := by omega
        have hsecond : width + (width + contracted.val) <
            width + width + width := by
          have hb := contracted.isLt
          omega
        simp only [Fin.append_left, Fin.append_right]
        simp [flatMiddleAssignment,
          hfirst, hsecond, Fin.natAdd]
        apply congrArg middle
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
  · have hfirst : ¬ width + (width + width) + last.val <
        width + width := by omega
    have hsecond : ¬ width + (width + width) + last.val <
        width + width + width := by omega
    have hthird : width + (width + width) + last.val <
        width + width + width + width := by
      have hb := last.isLt
      omega
    simp only [Fin.append_right]
    simp [flatMiddleAssignment,
      hfirst, hsecond, hthird, Fin.natAdd]
    apply congrArg middle
    apply Fin.ext
    change width + (width + width) + last.val -
      (width + width + width) = last.val
    omega

/-- The same physical fold retains a known global copy scalar. -/
theorem copiedMarkDiagonalGadget_matrix_scaled
    (width : ℕ)
    (copy : OrderedGadget F d (width + (width + width)))
    (markEffect : OrderedGadget F d (width + 0))
    (mark : (Fin width → Domain d) → F)
    (scalar : F)
    (hcopy : ∀ row column middle : Fin width → Domain d,
      copy.evaluate (Fin.append column
        (Fin.append (row ∘ Fin.revPerm)
          (middle ∘ Fin.revPerm))) =
        (if row = middle then scalar else 0) *
          (if middle = column then 1 else 0))
    (hmark : ∀ middle : Fin width → Domain d,
      markEffect.evaluate (middle ∘ Fin.cast (by omega)) =
        mark middle) :
    (copiedMarkDiagonalGadget width copy markEffect).operatorMatrix =
      scalar • Matrix.diagonal mark := by
  funext row column
  change (copiedMarkDiagonalGadget width copy markEffect).evaluate
    (rectangularOperatorAssignment width width row column) = _
  unfold copiedMarkDiagonalGadget
  rw [OrderedGadget.evaluate_castPortCount,
    OrderedGadget.evaluate_middleFold_eq_sum]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single row]
  · rw [OrderedGadget.expandMiddleAssignment_eq_flat]
    rw [OrderedGadget.evaluate_castPortCount]
    rw [OrderedGadget.evaluate_juxtapose]
    let assignment : Fin
        ((width + (width + width)) + (width + 0)) → Domain d :=
      fun index => flatMiddleAssignment (width + width) 0 width
        (rectangularOperatorAssignment width width row column ∘
          Fin.cast (by omega)) row (Fin.cast (by omega) index)
    have hshape : assignment =
        Fin.append
          (Fin.append column
            (Fin.append (row ∘ Fin.revPerm)
              (row ∘ Fin.revPerm)))
          (row ∘ Fin.cast (by omega)) :=
      copiedMark_flat_assignment width row column row
    change copy.evaluate (assignment ∘ Fin.castAdd (width + 0)) *
      markEffect.evaluate
        (assignment ∘ Fin.natAdd (width + (width + width))) = _
    rw [hshape]
    simp only [Function.comp_def, Fin.append_left, Fin.append_right]
    change copy.evaluate (Fin.append column
        (Fin.append (row ∘ Fin.revPerm)
          (row ∘ Fin.revPerm))) *
      markEffect.evaluate (row ∘ Fin.cast (by omega)) = _
    rw [hcopy row column row, hmark row]
    by_cases h : row = column
    · subst column
      simp [Matrix.diagonal_apply_eq]
    · simp [h, Matrix.diagonal_apply_ne]
  · intro middle _ hne
    rw [OrderedGadget.expandMiddleAssignment_eq_flat]
    rw [OrderedGadget.evaluate_castPortCount]
    rw [OrderedGadget.evaluate_juxtapose]
    let assignment : Fin
        ((width + (width + width)) + (width + 0)) → Domain d :=
      fun index => flatMiddleAssignment (width + width) 0 width
        (rectangularOperatorAssignment width width row column ∘
          Fin.cast (by omega)) middle (Fin.cast (by omega) index)
    have hshape : assignment =
        Fin.append
          (Fin.append column
            (Fin.append (row ∘ Fin.revPerm)
              (middle ∘ Fin.revPerm)))
          (middle ∘ Fin.cast (by omega)) :=
      copiedMark_flat_assignment width row column middle
    change copy.evaluate (assignment ∘ Fin.castAdd (width + 0)) *
      markEffect.evaluate
        (assignment ∘ Fin.natAdd (width + (width + width))) = _
    rw [hshape]
    simp only [Function.comp_def, Fin.append_left, Fin.append_right]
    change copy.evaluate (Fin.append column
        (Fin.append (row ∘ Fin.revPerm)
          (middle ∘ Fin.revPerm))) *
      markEffect.evaluate (middle ∘ Fin.cast (by omega)) = _
    rw [hcopy row column middle, hmark middle]
    simp [Ne.symm hne]
  · simp

/-- A complete actual cable-copy control, with its exact table in the
ordered physical boundary convention. This is the componentwise copy on
the full `width`-wire cable, rather than a chosen support slice. -/
structure ActualCableCopy (palette : Palette F d) (width : ℕ) where
  code : OrderedGadget F d (width + (width + width))
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed
      width (width + width)
  table : ∀ row column middle : Fin width → Domain d,
    code.evaluate (Fin.append column
      (Fin.append (row ∘ Fin.revPerm)
        (middle ∘ Fin.revPerm))) =
      (if row = middle then (1 : F) else 0) *
        (if middle = column then 1 else 0)

/-- A complete actual right-shore effect whose tensor table is the
given mark. The table may contain arbitrary zeros and has any width. -/
structure ActualMarkEffect (palette : Palette F d) {width : ℕ}
    (mark : (Fin width → Domain d) → F) where
  code : OrderedGadget F d (width + 0)
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed width 0
  table : ∀ middle : Fin width → Domain d,
    code.evaluate (middle ∘ Fin.cast (by omega)) = mark middle

/-- A listed right-palette signature is exactly an actual mark effect.
The two reversals in the palette decoder and radial corolla cancel, so
its table is read in the declared coordinate order. -/
noncomputable def ActualMarkEffect.ofRightPaletteCorolla
    (palette : Palette F d) (index : Fin palette.right.length) :
    ActualMarkEffect palette (palette.right.get index).table := by
  let arity := (palette.right.get index).arity
  let gadget := LabelledCode.decodedOrderedGadgetDependent
    (paletteCorolla palette true index)
    (paletteCorolla_wellFormed palette true index)
    (closedPaletteSignature palette)
  let hcount : gadget.shape.boundaryCount = arity + 0 := by
    simp [gadget, arity, LabelledCode.decodedOrderedGadgetDependent,
      paletteCorolla, paletteSide, LabelledCode.corollaDependent,
      ShapeCode.corolla]
  let effect := gadget.castPortCount hcount
  refine ⟨effect, ?_, ?_⟩
  · exact right_palette_corolla_mem palette index
  · intro middle
    change effect.evaluate (middle ∘ Fin.cast (by omega)) =
      (palette.right.get index).table middle
    dsimp only [effect]
    rw [OrderedGadget.evaluate_castPortCount hcount gadget]
    have h := paletteCorolla_orderedGadget_evaluate
      palette true index middle
    have hfun :
        ((middle ∘ Fin.cast (by omega : arity + 0 = arity)) ∘
          Fin.cast hcount) = middle := by
      funext port
      apply congrArg middle
      apply Fin.ext
      rfl
    rw [hfun]
    exact h

end SymPlGH.Bridge
