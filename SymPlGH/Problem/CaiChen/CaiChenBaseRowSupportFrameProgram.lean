module

public import SymPlGH.Problem.CSPMalTsevPublicSupportWitness
public import SymPlGH.Complexity.Structured.MalTsevDropLastFrameProgram

/-!
# Public base row-support frame printer

The last coordinate of a complete assignment is the base marginal
row coordinate. Dropping it from the source-built assignment-support
frame prints a candidate frame for nonzero base rows.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open CSP

/-- The public code pays for the assignment-support frame and the
final-coordinate projection. No marginal scalar query is used. -/
noncomputable def baseRowSupportFrameProgram
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    Program RawInstance (List (List (Fin d)))
      RawInstance.complexityBitEncoding
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  (malTsevDropLastFrameProgram d).comp
    (RawInstance.malTsevCompleteFrameProgram
      L operation tables default)

/-- The support frame program computes the support frames of the base rows. -/
@[simp] theorem baseRowSupportFrameProgram_run
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (baseRowSupportFrameProgram
      L operation tables default).run code =
      ((RawInstance.malTsevCompleteFrameProgram
        L operation tables default).run code).map
          List.dropLast := by
  simp [baseRowSupportFrameProgram]

/-- Projection does not increase the number of physical frame rows. -/
theorem baseRowSupportFrameProgram_length
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    ((baseRowSupportFrameProgram
      L operation tables default).run code).length =
      ((RawInstance.malTsevCompleteFrameProgram
        L operation tables default).run code).length := by
  simp

/-- Every projected row has one fewer coordinate than its
source assignment row, including the zero-variable case. -/
theorem baseRowSupportFrameProgram_row_length
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance)
    (row : List (Fin d))
    (hrow : row ∈
      (baseRowSupportFrameProgram
        L operation tables default).run code) :
    row.length = code.variableCount - 1 := by
  rw [baseRowSupportFrameProgram_run]
    at hrow
  obtain ⟨source, hsource, rfl⟩ :=
    List.mem_map.mp hrow
  rw [List.length_dropLast]
  exact congrArg (· - 1)
    (code.malTsevCompleteFrameProgram_row_length
      L operation tables default source hsource)

end SymPlGH.Problem.CaiChen
