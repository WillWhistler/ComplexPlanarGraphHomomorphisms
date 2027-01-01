module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportEvaluatorProgram
public import Mathlib.Algebra.Module.Pi

/-!
# Exact fixed-language affine-support evaluation

For a checked numeric Boolean CSP source, the total standard-TM2
machine evaluates the native weighted partition function. A failed
support eliminator yields zero by its no-solution theorem. A
successful eliminator uses the represented affine packet and exact
fixed-field Gaussian evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical BigOperators

local instance (priority := high) affineSupportEvaluatorAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineSupportEvaluatorModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

/-- Exact native weighted CSP value for every checked numeric source.
The fourth root and its fixed exact presentation are explicit
resources; no classification claim is used. -/
theorem FixedLanguageAffineSupportPhaseTables.evaluatorProgram_exact
    (hι : ι ^ 2 = -1)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (tables.evaluatorProgram P language).run code =
      (code.denoteWeighted language hwell).partitionFunction := by
  cases hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code with
  | none =>
      have hpacket :
          (tables.packetCompilerProgram P language).run code =
            none := by
        rw [tables.packetCompilerProgram_run P language code,
          hresult]
        rfl
      have hno := fixedAffineSupportEliminationProgram_none_no_support
        P language tables code hwell hresult
      have hnone
          (assignment : Fin code.variableCount → Fin 2) :
          ¬∀ row ∈
            (fixedAffineSupportAllRowsProgram
              P language tables).run code,
            BoolParityRow.Satisfied row
              (List.ofFn fun vertex =>
                decide (assignment vertex = 1)) := by
        intro hrows
        exact hno ⟨assignment,
          (fixedAffineSupportAllRows_satisfied_iff
            P language tables code hwell assignment).mp hrows⟩
      have hzero :
          (code.denoteWeighted language hwell).partitionFunction =
            0 := by
        rw [tables.raw_partitionFunction P language hι code hwell]
        have hsum :
            (∑ assignment : Fin code.variableCount → Fin 2,
              if ∀ row ∈
                  (fixedAffineSupportAllRowsProgram
                    P language tables).run code,
                    BoolParityRow.Satisfied row
                      (List.ofFn fun vertex =>
                        decide (assignment vertex = 1))
              then fourthPhase ι
                (tables.globalPhase P language code hwell
                  (fun vertex =>
                    if assignment vertex = 1 then 1 else 0))
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro assignment _
          exact ite_eq_right (hnone assignment)
        rw [hsum, mul_zero]
      rw [tables.evaluatorProgram_run P language code, hpacket]
      simp [hzero]
  | some basis =>
      obtain ⟨scalar, constantPhase, packet, hpacket, hvalue⟩ :=
        tables.packetCompiler_success_value P language hι
          code hwell basis hresult
      rw [tables.evaluatorProgram_run P language code, hpacket]
      simpa using hvalue.symm

end SymPlGH.Bridge
