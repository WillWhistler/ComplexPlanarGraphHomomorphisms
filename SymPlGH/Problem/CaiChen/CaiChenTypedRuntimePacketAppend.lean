module

public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketSource

/-!
# Certified runtime packet append

The packet printer accepts a proof-erased semantic lower-frame source.
Its output is a certified packet record. The append retains the exact
stack invariant and the source-relative byte allowance.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A certified client appending one packet to a runtime stack. -/
structure TypedRuntimePacketAppendClient
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) where
  printer : Program
    (CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (OriginalMarginalPacketRecord P L)
    (certifiedSourcePaidSuccessorSourceEncoding P L fallback
      operation defaultRecord)
    (originalMarginalPacketRecordEncoding P L)
  exact : ∀ source : CertifiedSourcePaidSuccessorSource P L
      fallback operation defaultRecord,
    source.val.val.2.length + 2 ≤
      source.val.val.1.val.variableCount →
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation source.val.val.1 source.val.val.2.length
        (printer.run source)
  sourceSize : ∀ source : CertifiedSourcePaidSuccessorSource P L
      fallback operation defaultRecord,
    source.val.val.2.length + 2 ≤
      source.val.val.1.val.variableCount →
    (originalMarginalPacketRecordEncoding P L).size
      (printer.run source) ≤
      completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.val.1)
  nextFrame : ∀ source : CertifiedSourcePaidSuccessorSource P L
      fallback operation defaultRecord,
    source.val.val.2.length + 2 ≤
      source.val.val.1.val.variableCount →
    (source.val.val.2 ++ [printer.run source]).length + 2 ≤
      source.val.val.1.val.variableCount →
    ∀ hpaid : IsSourcePaidOriginalMarginalPacketStack P L
        fallback operation source.val.val.1
          (source.val.val.2 ++ [printer.run source]),
      IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord
          ⟨(source.val.val.1,
            source.val.val.2 ++ [printer.run source]), hpaid⟩

/-- Append the certified printer's record to its input stack. -/
noncomputable def TypedRuntimePacketAppendClient.appendProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : TypedRuntimePacketAppendClient P L fallback
      operation defaultRecord) :
    Program (CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
      (OriginalMarginalPacketStack P L)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let Source := certifiedSourcePaidSuccessorSourceEncoding P L
    fallback operation defaultRecord
  let raw : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) Source Pair :=
    (Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsSourcePaidOriginalMarginalPacketStack P L fallback
          operation pair.1 pair.2)).comp
      (Program.eraseSubtype _
        (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
          operation defaultRecord))
  let stack := (projectSecond C Stack).comp raw
  let source : Program _ _ Source Source := Program.identity Source
  exact (appendPrintedPacketRecordProgram P L Source
    client.printer).comp (stack.fanout source)

/-- The append program appends the printed record. -/
@[simp] theorem TypedRuntimePacketAppendClient.appendProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : TypedRuntimePacketAppendClient P L fallback
      operation defaultRecord)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    client.appendProgram.run source =
      source.val.val.2 ++ [client.printer.run source] := by
  rfl

/-- Appending a packet keeps the runtime packet stack certified. -/
theorem TypedRuntimePacketAppendClient.append_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : TypedRuntimePacketAppendClient P L fallback
      operation defaultRecord)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (hroom : source.val.val.2.length + 2 ≤
      source.val.val.1.val.variableCount) :
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord source.val.val.1
        (client.appendProgram.run source) ∧
    (client.appendProgram.run source).length =
      source.val.val.2.length + 1 := by
  let input := source.val.val.1
  let stack := source.val.val.2
  let record := client.printer.run source
  have hrecord := client.exact source hroom
  have hsize := client.sourceSize source hroom
  have hvalid : IsValidOriginalMarginalPacketStack P L fallback
      operation input (stack ++ [record]) :=
    validOriginalMarginalPacketStack_snoc P L fallback operation
      input stack record source.val.property.1 hrecord
  have hrecords : ∀ selected ∈ stack ++ [record],
      (originalMarginalPacketRecordEncoding P L).size selected ≤
        completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input) := by
    intro selected hselected
    rcases List.mem_append.mp hselected with hold | hnew
    · exact source.val.property.2.2 selected hold
    · have heq : selected = record := by simpa using hnew
      subst selected
      exact hsize
  have hpaidNew : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input (stack ++ [record]) := by
    refine ⟨hvalid, ?_, hrecords⟩
    dsimp only [stack, input] at hroom ⊢
    simp only [List.length_append, List.length_singleton]
    omega
  rw [client.appendProgram_run]
  refine ⟨⟨hpaidNew, ?_⟩, by simp⟩
  intro _ hnextRoom
  exact client.nextFrame source hroom hnextRoom hpaidNew

end SymPlGH.Problem.CaiChen
