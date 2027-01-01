module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRuntimePacketGrammar
public import SymPlGH.Problem.CaiChen.CaiChenConditionalFinalStack

/-!
# Final packet source from a certified runtime grammar

The public checked CSP determines the final useful suffix depth and
the polynomial source cap. The certified grammar produces a physical
stack of length one less than the variable count. Its source-paid
projection is the input expected by the fixed final-row evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A certified grammar reaches the penultimate packet depth from
a bare checked CSP with at least two variables. -/
theorem CertifiedRuntimePacketGrammar.penultimate_certified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    let stack :=
      (selfGeneratingPacketStackSourceProgram P L
        grammar.nextProgram reset (finalPacketCapConstant P L)
        (finalPacketCapExponent P L)).run
          (input, input.val.variableCount - 1)
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input stack ∧
    stack.length + 1 = input.val.variableCount ∧
    (originalMarginalPacketStackEncoding P L).size stack ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  have hroom : input.val.variableCount - 1 + 1 ≤
      input.val.variableCount := by omega
  have h := grammar.sourceProgram_certified reset
    (finalPacketCapConstant P L) (finalPacketCapExponent P L)
    (finalPacketCap_majorant P L) input
    (input.val.variableCount - 1) hroom
  exact ⟨h.1, by omega, h.2.2⟩

/-- One fixed program prints the final physical stack from a
checked CSP on the positive packet branch. -/
noncomputable def CertifiedRuntimePacketGrammar.finalStackProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L)
      (OriginalMarginalPacketStack P L)
      (basePacketInputEncoding L)
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let In := basePacketInputEncoding L
  let N := natBitEncoding
  let raw : Program (BasePacketInput L) (CheckedRawCSP L)
      In C := Program.eraseSubtype C (IsBasePacketInput L)
  let level : Program (BasePacketInput L) ℕ In N :=
    (finalPacketLevelProgram L).comp raw
  exact (selfGeneratingPacketStackSourceProgram P L
    grammar.nextProgram reset (finalPacketCapConstant P L)
    (finalPacketCapExponent P L)).comp (raw.fanout level)

/-- The final stack program computes the self-generating packet stack. -/
@[simp] theorem CertifiedRuntimePacketGrammar.finalStackProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    (grammar.finalStackProgram reset).run input =
      (selfGeneratingPacketStackSourceProgram P L
        grammar.nextProgram reset (finalPacketCapConstant P L)
        (finalPacketCapExponent P L)).run
          (input.val, input.val.val.variableCount - 1) := by
  simp [CertifiedRuntimePacketGrammar.finalStackProgram]

/-- The final stack projects to source-paid exact packets and has
precisely the length required by the final-row evaluator. -/
theorem CertifiedRuntimePacketGrammar.finalStackProgram_sourcePaid
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input.val
      ((grammar.finalStackProgram reset).run input) ∧
    ((grammar.finalStackProgram reset).run input).length + 1 =
      input.val.val.variableCount := by
  have hcount : 2 ≤ input.val.val.variableCount := by
    exact input.property
  rw [grammar.finalStackProgram_run]
  have h := grammar.penultimate_certified reset input.val hcount
  exact ⟨h.1.sourcePaid, h.2.1⟩

/-- The final output source carries only the original checked CSP
and physical packet stack. The proof fields have no encoded bytes. -/
noncomputable def CertifiedRuntimePacketGrammar.finalSourceProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      (basePacketInputEncoding L)
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) := by
  let C := checkedRawCSPBitEncoding L
  let In := basePacketInputEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let raw : Program (BasePacketInput L) (CheckedRawCSP L)
      In C := Program.eraseSubtype C (IsBasePacketInput L)
  let stack : Program (BasePacketInput L)
      (OriginalMarginalPacketStack P L) In Stack :=
    grammar.finalStackProgram reset
  apply (raw.fanout stack).certifyOutput
  intro input
  exact (grammar.finalStackProgram_sourcePaid reset input).1

/-- The final source program pairs the input with the output of the final stack program. -/
@[simp] theorem CertifiedRuntimePacketGrammar.finalSourceProgram_run_val
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    ((grammar.finalSourceProgram reset).run input).val =
      (input.val, (grammar.finalStackProgram reset).run input) := by
  rfl

end SymPlGH.Problem.CaiChen
