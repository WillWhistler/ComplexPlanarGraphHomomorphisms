module

public import SymPlGH.Problem.CSPMalTsevPublicFrame
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge
public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic

/-!
# The Cai–Chen base support witness from a public CSP code

The completed source-paid frame constructor supplies the base support
frame `Phi_n` used at the start of Cai–Chen's descending row-class
construction. Here that physical list is normalized to the proved
common-prefix witness-table interface, and a physical membership scan
is shown to decide the original assignment support. Later marginal
row-class splitting is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity.Structured
open SymPlGH.Core

variable {d : ℕ} {K : Type*} [Field K]

/-- The public support is preserved by the Mal'tsev operation. -/
theorem RawInstance.malTsevPublicSupport_preserves
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    SymPlGH.PreservesRelation operation
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0) := by
  have hspec := rawConstraintSupportBlocks_spec
    L operation tables code hwell default
  have hpreserves :=
    malTsevPaletteConjunction_preserves
      default operation
      (fun _ : Fin code.variableCount → Fin d => True)
      (by intro _ _ _ _ _ _; trivial)
      (List.ofFn L.arity)
      (rawConstraintSupportBlocks 0
        (List.ofFn tables.table) code.constraints)
      hspec
  have hrelation :
      MalTsevPaletteConjunction default
        (fun _ : Fin code.variableCount → Fin d => True)
        (rawConstraintSupportBlocks 0
          (List.ofFn tables.table) code.constraints) =
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0) := by
    funext assignment
    exact propext
      (code.paletteConjunction_iff_support L
        operation tables hwell default assignment)
  simpa only [hrelation] using hpreserves

/-- The zero frame rows are empty. -/
theorem RawInstance.malTsevPublicZeroFrameProgram_row_length
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance)
    (row : List (Fin d))
    (hrow : row ∈
      (RawInstance.malTsevPublicZeroFrameProgram
        L operation tables default).run code) :
    row.length = 0 := by
  rw [RawInstance.malTsevPublicZeroFrameProgram_run,
    malTsevZeroVariableConstraintProgram_run] at hrow
  split_ifs at hrow <;> simp_all

/-- Every row of the complete frame has one entry per variable. -/
theorem RawInstance.malTsevCompleteFrameProgram_row_length
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance)
    (row : List (Fin d))
    (hrow : row ∈
      (RawInstance.malTsevCompleteFrameProgram
        L operation tables default).run code) :
    row.length = code.variableCount := by
  rw [RawInstance.malTsevCompleteFrameProgram_run]
    at hrow
  by_cases hzero : code.variableCount = 0
  · simp only [hzero, ↓reduceIte] at hrow
    exact (code.malTsevPublicZeroFrameProgram_row_length
      L operation tables default row hrow).trans
        hzero.symm
  · simp only [hzero, ↓reduceIte] at hrow
    exact code.malTsevPublicFrameProgram_row_length
      L operation tables default row hrow

/-- The public code pays for both the complete support frame and its
normalized physical witness table. The operation and fixed language
tables are constants of this standard TM2 program. -/
noncomputable def RawInstance.malTsevPublicNormalizedTableProgram
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    SymPlGH.Complexity.Structured.Program RawInstance
      ((List (ℕ × Fin d) × List (List (Fin d))) ×
        Option (List (Fin d)))
      RawInstance.complexityBitEncoding
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding
            (prodBitEncoding natBitEncoding
              (finBitEncoding d)))
          (listBitEncoding
            (listBitEncoding (finBitEncoding d))))
        (optionBitEncoding
          (listBitEncoding (finBitEncoding d)))) :=
  (malTsevFrameNormalizedShortTableProgram d
    operation).comp
      (RawInstance.variableMarkersProgram.fanout
        (RawInstance.malTsevCompleteFrameProgram
          L operation tables default))

/-- The normalised table program computes the normalised frame table. -/
@[simp] theorem RawInstance.malTsevPublicNormalizedTableProgram_run
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (RawInstance.malTsevPublicNormalizedTableProgram
      L operation tables default).run code =
      (malTsevFrameNormalizedShortTableProgram d
        operation).run
          (List.replicate code.variableCount (),
            (RawInstance.malTsevCompleteFrameProgram
              L operation tables default).run code) := by
  simp [RawInstance.malTsevPublicNormalizedTableProgram]

end SymPlGH.Problem.CSP
