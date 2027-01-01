module

public import SymPlGH.Problem.CaiChen.CaiChenBaseRowSupportPreservation

/-!
# Public source for the base marginal row frame

The public variable markers and assignment-support frame jointly pay
for the suffix-zero row-support frame. Both lists are printed from
the checked CSP code and have the required row lengths.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Print the markers and frame rows used by the base marginal
controller directly from the public CSP code. -/
noncomputable def baseRowFrameSourceProgram
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    Program RawInstance
      (List Unit × List (List (Fin d)))
      RawInstance.complexityBitEncoding
      (prodBitEncoding
        (listBitEncoding unitBitEncoding)
        (listBitEncoding
          (listBitEncoding (finBitEncoding d)))) :=
  ((dropLastFramedList unitBitEncoding).comp
    RawInstance.variableMarkersProgram).fanout
      (baseRowSupportFrameProgram
        L operation tables default)

/-- The base row frame program computes the row frames. -/
@[simp] theorem baseRowFrameSourceProgram_run
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (baseRowFrameSourceProgram
      L operation tables default).run code =
      ((List.replicate code.variableCount ()).dropLast,
        (baseRowSupportFrameProgram
          L operation tables default).run code) := by
  simp [baseRowFrameSourceProgram]

/-- Every resource required by the base support-frame interface is
obtained from the public code and fixed support tables. -/
theorem baseRowFrameSourceProgram_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) +
        0 = input.val.variableCount) :
    let source :=
      (baseRowFrameSourceProgram
        L operation tables default).run input.val
    source.1.length =
      originalMarginalPrefixArity P L (input, 0) ∧
    (∀ row ∈ source.2,
      row.length =
        originalMarginalPrefixArity P L (input, 0)) ∧
    MalTsevFrame
      (OriginalMarginalRowSupported P L (input, 0))
      (fun tuple => List.ofFn tuple ∈ source.2) ∧
    PreservesRelation operation
      (OriginalMarginalRowSupported P L (input, 0)) := by
  simp only [baseRowFrameSourceProgram_run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [originalMarginalPrefixArity]
  · intro row hrow
    have hlength :=
      baseRowSupportFrameProgram_row_length
        L operation tables default input.val row hrow
    simpa [originalMarginalPrefixArity] using hlength
  · exact baseRowSupportFrameProgram_isFrame
      P L operation hmalTsev tables default input hcount
  · exact originalMarginalRowSupported_zero_preserves
      P L operation tables default input hcount

end SymPlGH.Problem.CaiChen
