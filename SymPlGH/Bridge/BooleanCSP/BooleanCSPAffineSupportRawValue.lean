module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportRowCorrect
public import SymPlGH.Problem.BooleanCSPAffineSupportFactorization
public import Mathlib.Algebra.Module.Pi

/-!
# Checked numeric CSP value with affine support

The support equations printed from a checked numeric source select
exactly the assignments whose local weights have the specified
quadratic phase. This statement handles repeated variables and
nullary constraints; it does not evaluate the restricted sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) affineSupportRawAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineSupportRawModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Pull the fixed local quadratic phases back to the declared source
variables, independently of their support equations. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.globalPhase
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    BooleanModFourQuadratic
      (∑ c : Fin code.constraints.length,
        BooleanModFourQuadratic.pullbackPolar
          (tables.polar (code.labelAt hwell c))
          ((code.denoteWeighted language hwell).localBitLinearMap c)) :=
  (code.denoteWeighted language hwell).globalAffinePhase
    (fun c => tables.polar (code.labelAt hwell c))
    (fun c => tables.phase (code.labelAt hwell c))

/-- The weighted numeric CSP value is an exact quadratic phase sum
over assignments accepted by the source-paid parity-row printer. -/
theorem FixedLanguageAffineSupportPhaseTables.raw_partitionFunction
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (hι : ι ^ 2 = -1)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (code.denoteWeighted language hwell).partitionFunction =
      (∏ c : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell c)) *
        ∑ assignment : Fin code.variableCount → Fin 2,
          if ∀ row ∈
              (fixedAffineSupportAllRowsProgram P language tables).run code,
                BoolParityRow.Satisfied row
                  (List.ofFn fun vertex =>
                    decide (assignment vertex = 1))
          then fourthPhase ι
            (tables.globalPhase P language code hwell
              (fun vertex => if assignment vertex = 1 then 1 else 0))
          else 0 := by
  let support : (c : Fin code.constraints.length) →
      (Fin (language.arity (code.labelAt hwell c)) → Fin 2) → Prop :=
    fun c values =>
      ∀ row ∈ tables.supportRows (code.labelAt hwell c),
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (values port = 1))
  have hlocal (c : Fin code.constraints.length)
      (assignment : Fin code.variableCount → Fin 2) :
      (code.denoteWeighted language hwell).signature c
          ((code.denoteWeighted language hwell).localAssignment
            assignment c) =
        if support c
          ((code.denoteWeighted language hwell).localAssignment
            assignment c) then
          tables.scalar (code.labelAt hwell c) * fourthPhase ι
            (tables.phase (code.labelAt hwell c)
              (fun port =>
                if assignment
                    ((code.denoteWeighted language hwell).variableAt c port) = 1
                then 1 else 0))
        else 0 := by
    calc
      _ = if ∀ row ∈ tables.supportRows (code.labelAt hwell c),
            BoolParityRow.Satisfied row
              (List.ofFn fun port =>
                decide (((code.denoteWeighted language hwell).localAssignment
                  assignment c) port = 1))
          then tables.scalar (code.labelAt hwell c) * fourthPhase ι
            (tables.phase (code.labelAt hwell c)
              (fun port =>
                if ((code.denoteWeighted language hwell).localAssignment
                  assignment c) port = 1 then 1 else 0))
          else 0 :=
          tables.exact (code.labelAt hwell c)
            ((code.denoteWeighted language hwell).localAssignment
              assignment c)
      _ = _ := by
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [(code.denoteWeighted language hwell).partitionFunction_affineSupportPhase
    ι hι
    (fun c => tables.scalar (code.labelAt hwell c))
    (fun c => tables.polar (code.labelAt hwell c))
    (fun c => tables.phase (code.labelAt hwell c))
    support (by
      intro c assignment
      have h := hlocal c assignment
      by_cases hs : support c
          ((code.denoteWeighted language hwell).localAssignment
            assignment c)
      · rw [ite_eq_left hs] at h ⊢
        exact h
      · rw [ite_eq_right hs] at h ⊢
        exact h)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro assignment _
  have hsupport := fixedAffineSupportAllRows_satisfied_iff
    P language tables code hwell assignment
  have hcondition :
      (∀ c : (code.denoteWeighted language hwell).Constraint,
        support c
          ((code.denoteWeighted language hwell).localAssignment
            assignment c)) =
        (∀ row ∈
          (fixedAffineSupportAllRowsProgram P language tables).run code,
            BoolParityRow.Satisfied row
              (List.ofFn fun vertex => decide (assignment vertex = 1))) := by
    exact propext hsupport.symm
  exact ite_congr hcondition (fun _ => rfl) (fun _ => rfl)

end SymPlGH.Bridge
