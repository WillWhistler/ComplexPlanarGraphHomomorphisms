module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketStageOne
public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackAppend

/-!
# Uniform runtime packet-append interface

A fixed standard-TM2 printer can read the original CSP and a reached
physical stack, then print the next packet record. Exactness and the
original-source byte allowance are explicit local obligations. The
generic checked append preserves the source-paid stack invariant.
Physical provenance of the new record is a separate requirement for
regenerating later frames.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A single costed runtime printer with exactly the semantic and
byte obligations consumed by the generic packet append. -/
structure UniformRuntimePacketAppendClient
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) where
  printer : Program
    (CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (OriginalMarginalPacketRecord P L)
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L))
    (originalMarginalPacketRecordEncoding P L)
  exact : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input stack →
    1 ≤ stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input stack.length
        (printer.run (input, stack))
  sourceSize : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input stack →
    1 ≤ stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    (originalMarginalPacketRecordEncoding P L).size
      (printer.run (input, stack)) ≤
      completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input)

/-- Feed the same encoded source and stack to the fixed printer,
then append its one printed record. -/
noncomputable def UniformRuntimePacketAppendClient.stepProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (client : UniformRuntimePacketAppendClient P L fallback
      operation) :
    Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let S := originalMarginalPacketStackEncoding P L
  let In := prodBitEncoding C S
  let stack : Program _ _ In S := projectSecond C S
  let source : Program _ _ In In := Program.identity In
  exact (appendPrintedPacketRecordProgram P L In
    client.printer).comp (stack.fanout source)

/-- The uniform append client step program appends one runtime packet. -/
@[simp] theorem UniformRuntimePacketAppendClient.stepProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (client : UniformRuntimePacketAppendClient P L fallback
      operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) :
    client.stepProgram.run (input, stack) =
      stack ++ [client.printer.run (input, stack)] := by
  rfl

/-- The costed runtime append preserves exact packet validity and
the direct original-input byte envelope at every reached nonterminal
stage where its two local printer obligations hold. -/
theorem UniformRuntimePacketAppendClient.step_sourcePaid
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (client : UniformRuntimePacketAppendClient P L fallback
      operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hpaid : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (hnonempty : 1 ≤ stack.length)
    (hroom : stack.length + 2 ≤
      input.val.variableCount) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input (client.stepProgram.run (input, stack)) ∧
    (originalMarginalPacketStackEncoding P L).size
      (client.stepProgram.run (input, stack)) ≤
      2 * ((checkedRawCSPBitEncoding L).size input *
        (completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input) + 1) +
            1) := by
  let record := client.printer.run (input, stack)
  have hrecord := client.exact input stack hpaid hnonempty
    hroom
  have hsize := client.sourceSize input stack hpaid
    hnonempty hroom
  have hdepth : stack.length + 1 ≤
      input.val.variableCount := by omega
  rw [client.stepProgram_run]
  have hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input (stack ++ [record]) :=
    validOriginalMarginalPacketStack_snoc P L fallback
      operation input stack record hpaid.1 hrecord
  have hrecords : ∀ selected ∈ stack ++ [record],
      (originalMarginalPacketRecordEncoding P L).size
        selected ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input) := by
    intro selected hselected
    rcases List.mem_append.mp hselected with hold | hnew
    · exact hpaid.2.2 selected hold
    · have heq : selected = record := by
        simpa using hnew
      subst selected
      exact hsize
  have hpaidNew : IsSourcePaidOriginalMarginalPacketStack
      P L fallback operation input (stack ++ [record]) := by
    refine ⟨hvalid, ?_, hrecords⟩
    simpa only [List.length_append, List.length_singleton]
      using hdepth
  exact ⟨hpaidNew,
    originalMarginalPacketStack_size_le_source P L input
      (stack ++ [record]) hpaidNew.2.1 hpaidNew.2.2⟩

end SymPlGH.Problem.CaiChen
