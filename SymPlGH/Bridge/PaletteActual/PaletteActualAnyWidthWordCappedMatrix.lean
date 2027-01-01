module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedFold

/-!
# Exact matrix meaning of a homogeneous actual word

Each source entry is a complete actual standard-shore fixed-palette code
at one supplied width. The uniform step's fallback is never taken, so its
literal physical fold has the chronological matrix product. Combining
this with the capped host gives an exact public program result whenever
the supplied unary cap covers every true prefix code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- A complete actual square gadget at one specified cable width. -/
abbrev ActualPaletteFixedWidthOperator
    (palette : Palette F d) (width : ℕ) :=
  {gadget : OrderedGadget F d (width + width) //
    gadget ∈ (paletteRectangularGadgetClass palette).allowed width width}

/-- Repack a fixed-width actual gadget in its checked-width public code. -/
def ActualPaletteFixedWidthOperator.asAnyWidth
    {palette : Palette F d} {width : ℕ}
    (gadget : ActualPaletteFixedWidthOperator palette width) :
    ActualPaletteAnyWidthOperator palette :=
  ⟨⟨width, gadget.val⟩, gadget.property⟩

/-- Chronological product of the source operator matrices. -/
def actualPaletteWordMatrix
    {palette : Palette F d} {width : ℕ}
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width)) :
    Matrix (Fin width → Domain d) (Fin width → Domain d) F :=
  entries.foldl (fun matrix entry =>
    entry.val.operatorMatrix * matrix) initial.val.operatorMatrix

/-- Every homogeneous prefix of the uniform machine remains at the
supplied width and represents exactly the chronological matrix product. -/
theorem actualPaletteAnyWidthWordStep_stateAfter_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width)) :
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth
          (entries.map ActualPaletteFixedWidthOperator.asAnyWidth) =
        result.asAnyWidth ∧
      result.val.operatorMatrix =
        actualPaletteWordMatrix initial entries := by
  induction entries generalizing initial with
  | nil =>
      exact ⟨initial, rfl, rfl⟩
  | cons entry rest ih =>
      let next := (actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run (initial.asAnyWidth, entry.asAnyWidth)
      have hvalue : next.val =
          (⟨width, initial.val.verticalCompose entry.val⟩ :
            AnyWidthOperator F d) :=
        actualPaletteAnyWidthWordStepProgram_run_sameWidth
          palette signatureEncoding width initial.val entry.val
            initial.property entry.property
      have hallowed : initial.val.verticalCompose entry.val ∈
          (paletteRectangularGadgetClass palette).allowed
            width width := by
        have h := next.property
        rw [hvalue] at h
        exact h
      let nextFixed : ActualPaletteFixedWidthOperator palette width :=
        ⟨initial.val.verticalCompose entry.val, hallowed⟩
      have hnext : next = nextFixed.asAnyWidth := by
        apply Subtype.ext
        exact hvalue
      obtain ⟨result, hresult, hmatrix⟩ := ih nextFixed
      refine ⟨result, ?_, ?_⟩
      · change stateAfter
            (actualPaletteAnyWidthWordStepProgram palette
              signatureEncoding).run next
            (rest.map ActualPaletteFixedWidthOperator.asAnyWidth) =
          result.asAnyWidth
        rw [hnext]
        exact hresult
      · rw [hmatrix]
        simp only [actualPaletteWordMatrix, List.foldl_cons]
        rw [show nextFixed.val.operatorMatrix =
            entry.val.operatorMatrix * initial.val.operatorMatrix from
          OrderedGadget.operatorMatrix_verticalCompose
            initial.val entry.val]

/-- Under the explicit source-paid prefix cap, the standard TM2 prints
a genuinely actual fixed-palette gadget with the exact chronological
matrix product of the complete supplied generator codes. -/
theorem actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_prefixBound
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width cap : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width))
    (hprefix : ∀ consumed remaining,
      entries.map ActualPaletteFixedWidthOperator.asAnyWidth =
          consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤ cap) :
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, initial.asAnyWidth),
            entries.map ActualPaletteFixedWidthOperator.asAnyWidth) =
        (cap, result.asAnyWidth) ∧
      result.val.operatorMatrix =
        actualPaletteWordMatrix initial entries := by
  obtain ⟨result, hresult, hmatrix⟩ :=
    actualPaletteAnyWidthWordStep_stateAfter_matrix
      palette signatureEncoding width initial entries
  refine ⟨result, ?_, hmatrix⟩
  rw [actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
    palette signatureEncoding cap initial.asAnyWidth
      (entries.map ActualPaletteFixedWidthOperator.asAnyWidth) hprefix]
  rw [foldWords_eq_stateAfter, hresult]

end SymPlGH.Bridge
