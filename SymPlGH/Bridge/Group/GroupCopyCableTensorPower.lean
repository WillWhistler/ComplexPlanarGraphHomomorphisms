module

public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Core.Finite.FiniteCopyCablePermutation

/-!
# Componentwise copying from one actual strand

At width `k`, horizontal placement of `k` copies of one trivalent
control gives the interleaved output word. The control's known scalar
is raised to the number of copies. A separate actual output shuffle
converts this word to the two-block full-cable copy.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

/-- One physical group-copy strand, with its exact projective scalar.
The output row has two entries, both equal to the one input colour. -/
structure ActualOneStrandCopy (palette : Palette F d) where
  code : OrderedGadget F d (1 + 2)
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed 1 2
  scalar : Fˣ
  table : ∀ row : Fin 2 → Domain d,
      ∀ column : Fin 1 → Domain d,
    code.rectangularOperatorMatrix row column =
      if row = (fun _ => column 0) then (scalar : F) else 0

/-- The literal tensor power of a one-strand copy. Its output order is
interleaved before applying the cable shuffle. -/
def rawCableCopyTensor (palette : Palette F d)
    (one : ActualOneStrandCopy palette) :
    (width : ℕ) →
      OrderedGadget F d (width + (width + width))
  | 0 => (OrderedGadget.identity F d 0).castPortCount (by omega)
  | width + 1 =>
      (OrderedGadget.rectangularHorizontalJuxtapose
        (a := width) (b := width + width) (c := 1) (d := 2)
        (rawCableCopyTensor palette one width) one.code).castPortCount
          (by omega)

/-- The raw cable copy tensor is an actual boundary. -/
theorem rawCableCopyTensor_actual
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (width : ℕ) :
    rawCableCopyTensor palette one width ∈
      (paletteRectangularGadgetClass palette).allowed
        width (width + width) := by
  induction width with
  | zero =>
      change (OrderedGadget.identity F d 0).castPortCount
        (by omega) ∈
          (paletteRectangularGadgetClass palette).allowed 0 (0 + 0)
      exact (paletteRectangularGadgetClass palette).identity_mem 0
  | succ width ih =>
      change (OrderedGadget.rectangularHorizontalJuxtapose
        (a := width) (b := width + width) (c := 1) (d := 2)
        (rawCableCopyTensor palette one width) one.code).castPortCount
          (by omega) ∈
        (paletteRectangularGadgetClass palette).allowed
          (width + 1) ((width + 1) + (width + 1))
      have hhorizontal := actual_rectangularHorizontalJuxtapose
        palette (a := width) (b := width + width) (c := 1) (d := 2)
          (rawCableCopyTensor palette one width) one.code
          ih one.actual
      have houtput : (width + width) + 2 =
          (width + 1) + (width + 1) := by omega
      exact actual_rectangularOutputCast palette houtput
        (OrderedGadget.rectangularHorizontalJuxtapose
          (a := width) (b := width + width) (c := 1) (d := 2)
          (rawCableCopyTensor palette one width) one.code) hhorizontal

/-- The horizontal tensor power has exactly the interleaved copy table,
with the known scalar raised to the cable width. -/
theorem rawCableCopyTensor_matrix
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (width : ℕ) (row : Fin (width + width) → Domain d)
    (column : Fin width → Domain d) :
    (rawCableCopyTensor palette one width).rectangularOperatorMatrix
        row column =
      if row = interleavedCableCopyRow width column
      then (one.scalar : F) ^ width else 0 := by
  classical
  induction width with
  | zero =>
      have hrow : row = interleavedCableCopyRow 0 column :=
        by funext index; exact Fin.elim0 index
      simp only [hrow, ↓reduceIte, pow_zero]
      change ((OrderedGadget.identity F d 0).castPortCount
        (by omega)).evaluate
          (rectangularOperatorAssignment 0 0
            (interleavedCableCopyRow 0 column) column) = 1
      rw [OrderedGadget.evaluate_castPortCount]
      exact OrderedGadget.evaluate_empty d _
  | succ width ih =>
      let houtput : (width + width) + 2 =
          (width + 1) + (width + 1) := by omega
      change (OrderedGadget.rectangularHorizontalJuxtapose
        (a := width) (b := width + width) (c := 1) (d := 2)
        (rawCableCopyTensor palette one width) one.code |>.castPortCount
          (congrArg (width + 1 + ·) houtput)).rectangularOperatorMatrix
            row column = _
      rw [OrderedGadget.rectangularOperatorMatrix_outputCast houtput,
        OrderedGadget.rectangularOperatorMatrix_rectangularHorizontalJuxtapose]
      rw [ih, one.table]
      have hlast :
          (column ∘ Fin.natAdd width) (0 : Fin 1) =
            column (Fin.last width) := by
        apply congrArg column
        apply Fin.ext
        rfl
      rw [hlast]
      have hsplit := interleavedCableCopyRow_succ_eq_iff
        width row column
      have hcastSucc : (column ∘ Fin.castSucc) =
          (column ∘ Fin.castAdd 1) := by
        funext index
        rfl
      rw [hcastSucc] at hsplit
      simp only [hsplit, pow_succ]
      by_cases hfirst :
          ((row ∘ Fin.cast houtput) ∘ Fin.castAdd 2) =
            interleavedCableCopyRow width (column ∘ Fin.castAdd 1)
      · by_cases hsecond :
          ((row ∘ Fin.cast houtput) ∘ Fin.natAdd (width + width)) =
            (fun _ : Fin 2 => column (Fin.last width))
        · simp [hfirst, hsecond]
        · simp [hfirst, hsecond]
      · simp [hfirst]

/-- The literal side-by-side compiler uses one trivalent code per
cable coordinate and has exact linear item count. -/
theorem rawCableCopyTensor_itemCount
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (width : ℕ) :
    (rawCableCopyTensor palette one width).itemCount =
      width * one.code.itemCount := by
  induction width with
  | zero =>
      simp [rawCableCopyTensor]
  | succ width ih =>
      change (OrderedGadget.rectangularHorizontalJuxtapose
        (a := width) (b := width + width) (c := 1) (d := 2)
        (rawCableCopyTensor palette one width) one.code |>.castPortCount
          (by omega)).itemCount = _
      rw [OrderedGadget.castPortCount_itemCount,
        OrderedGadget.itemCount_rectangularHorizontalJuxtapose, ih]
      simp [Nat.succ_mul]

end SymPlGH.Bridge
