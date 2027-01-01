module

public import SymPlGH.Problem.CaiChen.CaiChenUniformPhysicalRecord
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid append of a completed physical marginal record

One checked split-local source is erased into a scalar-independent
physical record and appended to a framed stack. Its bits are paid by
the encoded split-local source. Semantic validity of the frame and
cache remains a separate invariant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Append one physically completed split to the uniform record
stack. The new record is read from the encoded input. -/
noncomputable def appendCompletedHigherPhysicalRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      (List (OriginalMarginalPhysicalRecord P L) ×
        SplitLocalClassRetained P L scalar)
      (List (OriginalMarginalPhysicalRecord P L))
      (prodBitEncoding
        (listBitEncoding
          (originalMarginalPhysicalRecordEncoding P L))
        (splitLocalClassRetainedEncoding P L scalar))
      (listBitEncoding
        (originalMarginalPhysicalRecordEncoding P L)) := by
  let R := originalMarginalPhysicalRecordEncoding P L
  let S := splitLocalClassRetainedEncoding P L scalar
  let ListR := listBitEncoding R
  let stack : Program _ _ (prodBitEncoding ListR S) ListR :=
    projectFirst ListR S
  let retained : Program _ _ (prodBitEncoding ListR S) S :=
    projectSecond ListR S
  let newRecord :=
    (completedHigherPhysicalRecordProgram P L scalar).comp
      retained
  let one := (singletonFramedList R).comp newRecord
  exact (appendFramedList R).comp (stack.fanout one)

/-- The append program appends the completed physical record. -/
@[simp] theorem appendCompletedHigherPhysicalRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (stack : List (OriginalMarginalPhysicalRecord P L))
    (retained : SplitLocalClassRetained P L scalar) :
    (appendCompletedHigherPhysicalRecordProgram P L scalar).run
      (stack, retained) =
        stack ++ [(retained.1.val, retained.2)] := by
  rfl

end SymPlGH.Problem.CaiChen
