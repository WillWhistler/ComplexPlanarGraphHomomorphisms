module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChen.CaiChenBaseBuiltSuccessorSource
public import SymPlGH.Problem.CaiChen.CaiChenRuntimePacketGrammarPenultimate

/-!
# Certified runtime packet grammar

A source-paid stack alone does not certify that its physical top packet
prints the semantic lower frame used by the recursive successor search.
This module carries that certificate at exactly the depths from which
another packet will be appended. All certificates are proof erased; the
program input remains the checked CSP and its physical packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Exact packets and a semantic top lower frame whenever the next
nonterminal packet will be requested. At a terminal depth, including
the singleton root for a two-variable CSP, no lower frame is needed. -/
structure IsCertifiedSourcePaidPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) : Prop where
  sourcePaid : IsSourcePaidOriginalMarginalPacketStack P L
    fallback operation input stack
  lowerFrame : 0 < stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord ⟨(input, stack), sourcePaid⟩

/-- The stronger invariant projects to the public source-paid
packet-stack source without adding encoded data. -/
def IsCertifiedSourcePaidPacketStack.toSource
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    {input : CheckedRawCSP L}
    {stack : OriginalMarginalPacketStack P L}
    (h : IsCertifiedSourcePaidPacketStack P L fallback
      operation defaultRecord input stack) :
    SourcePaidPacketStackSource P L fallback operation :=
  ⟨(input, stack), h.sourcePaid⟩

/-- No semantic top frame is requested from the empty stack. -/
theorem certifiedSourcePaidPacketStack_nil
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L) :
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input [] := by
  refine ⟨sourcePaidOriginalMarginalPacketStack_nil P L
    fallback operation input, ?_⟩
  intro hpositive _
  simp at hpositive

/-- One fixed printer appends a packet under the semantic top-frame
certificate, and certifies the new top when another append is useful.
The output certificate is required only when the new stack has room
for a further successor packet. -/
structure CertifiedRuntimePacketAppendClient
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) where
  printer : Program
    (CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (OriginalMarginalPacketRecord P L)
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L))
    (originalMarginalPacketRecordEncoding P L)
  exact : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input stack →
    0 < stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input stack.length (printer.run (input, stack))
  sourceSize : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input stack →
    0 < stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    (originalMarginalPacketRecordEncoding P L).size
      (printer.run (input, stack)) ≤
      completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input)
  nextFrame : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input stack →
    0 < stack.length →
    stack.length + 2 ≤ input.val.variableCount →
    (stack ++ [printer.run (input, stack)]).length + 2 ≤
      input.val.variableCount →
    ∀ hpaid : IsSourcePaidOriginalMarginalPacketStack P L
        fallback operation input
          (stack ++ [printer.run (input, stack)]),
      IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord
          ⟨(input, stack ++ [printer.run (input, stack)]), hpaid⟩

/-- Physical append of the fixed printer's record. -/
noncomputable def CertifiedRuntimePacketAppendClient.stepProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : CertifiedRuntimePacketAppendClient P L fallback
      operation defaultRecord) :
    Program (CheckedRawCSP L × OriginalMarginalPacketStack P L)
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

/-- The append client step program appends one certified runtime packet. -/
@[simp] theorem CertifiedRuntimePacketAppendClient.stepProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : CertifiedRuntimePacketAppendClient P L fallback
      operation defaultRecord)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) :
    client.stepProgram.run (input, stack) =
      stack ++ [client.printer.run (input, stack)] := by
  rfl

/-- The certified append preserves exactness, source-relative packet
bytes, and the next usable lower frame. -/
theorem CertifiedRuntimePacketAppendClient.step_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (client : CertifiedRuntimePacketAppendClient P L fallback
      operation defaultRecord)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hcert : IsCertifiedSourcePaidPacketStack P L fallback
      operation defaultRecord input stack)
    (hnonempty : 0 < stack.length)
    (hroom : stack.length + 2 ≤ input.val.variableCount) :
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input (client.stepProgram.run (input, stack)) ∧
    (client.stepProgram.run (input, stack)).length =
      stack.length + 1 := by
  let record := client.printer.run (input, stack)
  have hrecord := client.exact input stack hcert hnonempty hroom
  have hsize := client.sourceSize input stack hcert hnonempty hroom
  have hvalid : IsValidOriginalMarginalPacketStack P L fallback
      operation input (stack ++ [record]) :=
    validOriginalMarginalPacketStack_snoc P L fallback operation
      input stack record hcert.sourcePaid.1 hrecord
  have hrecords : ∀ selected ∈ stack ++ [record],
      (originalMarginalPacketRecordEncoding P L).size selected ≤
        completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input) := by
    intro selected hselected
    rcases List.mem_append.mp hselected with hold | hnew
    · exact hcert.sourcePaid.2.2 selected hold
    · have heq : selected = record := by simpa using hnew
      subst selected
      exact hsize
  have hpaidNew : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input (stack ++ [record]) := by
    refine ⟨hvalid, ?_, hrecords⟩
    simp only [List.length_append, List.length_singleton]
    omega
  rw [client.stepProgram_run]
  refine ⟨⟨hpaidNew, ?_⟩, by simp⟩
  intro _ hnextRoom
  exact client.nextFrame input stack hcert hnonempty hroom
    hnextRoom hpaidNew

/-- The fixed root and recursive append form a runtime grammar with
a certified top frame at every useful successor depth. -/
structure CertifiedRuntimePacketGrammar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) where
  root : Program (CheckedRawCSP L)
    (OriginalMarginalPacketStack P L)
    (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)
  root_sourcePaid : ∀ input : CheckedRawCSP L,
    2 ≤ input.val.variableCount →
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input (root.run input) ∧
    (root.run input).length = 1
  root_lowerFrame : ∀ input : CheckedRawCSP L,
    3 ≤ input.val.variableCount →
    ∀ hpaid : IsSourcePaidOriginalMarginalPacketStack P L
        fallback operation input (root.run input),
      IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord ⟨(input, root.run input), hpaid⟩
  append : CertifiedRuntimePacketAppendClient P L fallback
    operation defaultRecord

/-- The root has a certified lower frame exactly when the next
packet exists. The two-variable root is already terminal. -/
theorem CertifiedRuntimePacketGrammar.root_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input (grammar.root.run input) ∧
    (grammar.root.run input).length = 1 := by
  obtain ⟨hpaid, hlength⟩ := grammar.root_sourcePaid input hcount
  refine ⟨⟨hpaid, ?_⟩, hlength⟩
  intro _ hroom
  exact grammar.root_lowerFrame input (by omega) hpaid

/-- One fixed machine chooses the root printer on the empty stack
and the certified recursive append otherwise. -/
noncomputable def CertifiedRuntimePacketGrammar.nextProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord) :
    Program (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let In := prodBitEncoding C Stack
  let checked : Program _ (CheckedRawCSP L) In C :=
    projectFirst C Stack
  let stack : Program _ (OriginalMarginalPacketStack P L)
      In Stack := projectSecond C Stack
  let length : Program _ ℕ In natBitEncoding :=
    (lengthFramedList
      (originalMarginalPacketRecordEncoding P L)).comp stack
  let one : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 1
  let isEmpty : Program _ Bool In boolBitEncoding :=
    lessThan.comp (length.fanout one)
  let root := grammar.root.comp checked
  let append := grammar.append.stepProgram
  exact (selectByBool Stack).comp
    (isEmpty.fanout (root.fanout append))

/-- The grammar's next-packet program runs the root printer on an empty stack and the append client
    step otherwise. -/
@[simp] theorem CertifiedRuntimePacketGrammar.nextProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) :
    grammar.nextProgram.run (input, stack) =
      if stack.length < 1 then grammar.root.run input
      else grammar.append.stepProgram.run (input, stack) := by
  have hlength :
      ((lengthFramedList
        (originalMarginalPacketRecordEncoding P L)).comp
          (projectSecond (checkedRawCSPBitEncoding L)
            (originalMarginalPacketStackEncoding P L))).run
              (input, stack) = stack.length := by
    rfl
  simp [CertifiedRuntimePacketGrammar.nextProgram, hlength]

/-- A useful successor step preserves both source-paid exactness
and the semantic top-frame certificate needed at the next step. -/
theorem CertifiedRuntimePacketGrammar.next_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hcert : IsCertifiedSourcePaidPacketStack P L fallback
      operation defaultRecord input stack)
    (hroom : stack.length + 2 ≤ input.val.variableCount) :
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input (grammar.nextProgram.run
        (input, stack)) ∧
    (grammar.nextProgram.run (input, stack)).length =
      stack.length + 1 := by
  by_cases hempty : stack.length < 1
  · have hzero : stack.length = 0 := by omega
    have htwo : 2 ≤ input.val.variableCount := by omega
    rw [grammar.nextProgram_run, ite_eq_left hempty]
    obtain ⟨hroot, hlen⟩ := grammar.root_certified input htwo
    exact ⟨hroot, by omega⟩
  · have hnonempty : 0 < stack.length := by omega
    rw [grammar.nextProgram_run, ite_eq_right hempty]
    exact grammar.append.step_certified input stack hcert
      hnonempty hroom

/-- The literal finite-type root printer satisfies the stronger
root obligation. -/
theorem basePacketTotalStackProgram_certifiedRoot
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    let root := (basePacketTotalStackProgram P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent houtput
      rayReset cacheReset classReset).run input
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input root ∧ root.length = 1 := by
  let root := (basePacketTotalStackProgram P L hfinite fallback
    operation hmalTsev tables scalarConstant exponent houtput
    rayReset cacheReset classReset).run input
  have hstage := basePacketTotalStackProgram_stage_one P L
    certificate hfinite fallback operation hmalTsev hcommon
    tables scalarConstant exponent houtput rayReset cacheReset
    classReset input hcount
  refine ⟨⟨hstage.1, ?_⟩, hstage.2⟩
  intro _ hroom
  have hbuilt := basePacketTotalStackProgram_builtSuccessor P L
    certificate hfinite fallback operation hmalTsev hcommon
    tables scalarConstant exponent houtput rayReset cacheReset
    classReset input (by omega)
  let source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev :=
    ⟨⟨(input, root), hstage.1⟩,
      ⟨hbuilt.2.1, hbuilt.2.2.1, hbuilt.2.2.2⟩⟩
  exact builtSourcePaidSuccessorSource_certifiedLowerFrame P L
    certificate hfinite fallback operation hmalTsev hcommon
    defaultRecord source

/-- The same source-capped packet-stack machine reaches any useful
depth while retaining the semantic certificate at every remaining
successor split. -/
theorem CertifiedRuntimePacketGrammar.sourceProgram_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (constant exponent : ℕ)
    (hmajorant : ∀ sourceBits,
      selfGeneratingPacketStackStateBudget P L sourceBits ≤
        constant * (sourceBits + 1) ^ exponent)
    (input : CheckedRawCSP L) (level : ℕ)
    (hlevel : level + 1 ≤ input.val.variableCount) :
    let output :=
      (selfGeneratingPacketStackSourceProgram P L
        grammar.nextProgram reset constant exponent).run
          (input, level)
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input output ∧
    output.length = level ∧
    (originalMarginalPacketStackEncoding P L).size output ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  exact selfGeneratingPacketStackSourceProgram_invariant_penultimate
    P L fallback operation
    (IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord)
    (fun _ _ hcert => hcert.sourcePaid)
    grammar.nextProgram reset
    (fun input stack hcert hroom =>
      grammar.next_certified input stack hcert hroom)
    constant exponent hmajorant
    (fun input => certifiedSourcePaidPacketStack_nil P L fallback
      operation defaultRecord input)
    input level hlevel

end SymPlGH.Problem.CaiChen
