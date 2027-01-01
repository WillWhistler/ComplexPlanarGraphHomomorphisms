module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassEntry
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid successor class sweep

The runtime stack-bearing source is retained for each of the fixed
domain's numeric class names. Each entry is printed by the same
costed source program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)

/-- One costed sweep of all numeric ray names. -/
noncomputable def sourcePaidSuccessorClassSweepProgram :
    Program
      (SourcePaidSuccessorClassRetained P L fallback operation)
      (List (SplitLocalClassEntry P))
      (sourcePaidSuccessorClassRetainedEncoding P L
        fallback operation)
      (listBitEncoding (splitLocalClassEntryEncoding P)) := by
  let R := sourcePaidSuccessorClassRetainedEncoding P L
    fallback operation
  let FinEnc := finBitEncoding d
  let retained : Program _
      (SourcePaidSuccessorClassRetained P L fallback operation)
      R R := Program.identity R
  let names : Program _ (List (Fin d)) R
      (listBitEncoding FinEnc) :=
    constant R (listBitEncoding FinEnc) (List.finRange d)
  exact (retainedWordRow
    (sourcePaidSuccessorClassEntryProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset)).comp (retained.fanout names)

/-- The class sweep program computes the successor class entries of every class. -/
@[simp] theorem sourcePaidSuccessorClassSweepProgram_run
    (retained : SourcePaidSuccessorClassRetained P L fallback
      operation) :
    (sourcePaidSuccessorClassSweepProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset).run retained =
      (List.finRange d).map fun classId =>
        (sourcePaidSuccessorClassEntryProgram P L fallback
          operation default capConstant capExponent hexactRow
          reset).run (retained, classId) := by
  simp [sourcePaidSuccessorClassSweepProgram,
    Program.comp_run, retainedWordRow_run,
    Program.fanout_run]

/-- The class sweep has one entry per class. -/
theorem sourcePaidSuccessorClassSweepProgram_length
    (retained : SourcePaidSuccessorClassRetained P L fallback
      operation) :
    ((sourcePaidSuccessorClassSweepProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset).run retained).length = d := by
  rw [sourcePaidSuccessorClassSweepProgram_run]
  simp

end

end SymPlGH.Problem.CaiChen
