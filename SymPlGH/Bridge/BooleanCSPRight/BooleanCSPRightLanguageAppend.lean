module

public import SymPlGH.Bridge.Challenge.ChallengeSemantics
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Paid inclusion into an appended right CSP language

Appending fixed relation labels preserves every old checked numeric
instance byte for byte. The same variables and ordered scope table
therefore have exactly the same partition function in the larger
language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {d : ℕ}

private theorem appendSignature_get {K : Type}
    (old suffix : List (SymPlGH.Statement.Signature K d)) (label : Fin old.length) :
    (old ++ suffix).get ⟨label.val, by simp only [List.length_append]; omega⟩ = old.get label := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_append_left label.isLt

private def checkedRawRightAppend {K : Type}
    (old suffix : List (SymPlGH.Statement.Signature K d))
    (input : CheckedRawCSP (languageOfList old)) :
    CheckedRawCSP (languageOfList (old ++ suffix)) := by
  refine ⟨input.val, ⟨?_⟩⟩
  intro row present
  have checked := input.property.constraintWellFormed row present
  let label : Fin old.length := ⟨row.label, checked.label_lt⟩
  have bound : row.label < (languageOfList (old ++ suffix)).signatureCount := by
    change row.label < (old ++ suffix).length
    simp only [List.length_append]
    exact Nat.lt_of_lt_of_le label.isLt (Nat.le_add_right _ _)
  refine ⟨bound, ?_, checked.variables_lt⟩
  change row.scope.length = ((old ++ suffix).get ⟨label.val, bound⟩).arity
  rw [appendSignature_get old suffix label]
  exact checked.scopeLength

private theorem scopeTable_congr {K : Type}
    (first second : SymPlGH.Statement.Signature K d) (same : first = second)
    (scope : List ℕ) {size : ℕ} (scopeBound : ∀ i ∈ scope, i < size)
    (firstLength : scope.length = first.arity) (secondLength : scope.length = second.arity)
    (assign : Fin size → Fin d) :
    first.table (fun port => assign (Encoding.Table.boundedEntry scope firstLength scopeBound port)) =
      second.table (fun port => assign (Encoding.Table.boundedEntry scope secondLength scopeBound port)) := by
  cases same
  rfl

private theorem checkedRawRightAppend_value {K : Type} [CommSemiring K]
    (old suffix : List (SymPlGH.Statement.Signature K d))
    (input : CheckedRawCSP (languageOfList old)) :
    checkedRawCSPPartition (languageOfList (old ++ suffix)) (checkedRawRightAppend old suffix input) =
      checkedRawCSPPartition (languageOfList old) input := by
  let output := checkedRawRightAppend old suffix input
  change (∑ a : Fin input.val.variableCount → Fin d,
    (output.val.denoteWeighted (languageOfList (old ++ suffix)) output.property).assignmentWeight a) =
    ∑ a : Fin input.val.variableCount → Fin d,
      (input.val.denoteWeighted (languageOfList old) input.property).assignmentWeight a
  apply Finset.sum_congr rfl
  intro assignment _
  refine (RawInstance.assignmentWeight_eq_rawProduct _ output.val output.property assignment).trans
    (Eq.trans ?_ (RawInstance.assignmentWeight_eq_rawProduct _ input.val input.property assignment).symm)
  apply congrArg List.prod
  apply List.map_congr_left
  intro row present
  have oldRow := input.property.constraintWellFormed row present
  have newRow := output.property.constraintWellFormed row present
  refine (RawConstraint.weightAt_checked _ _ row newRow assignment).trans
    (Eq.trans ?_ (RawConstraint.weightAt_checked _ _ row oldRow assignment).symm)
  exact scopeTable_congr _ _ (appendSignature_get old suffix ⟨row.label, oldRow.label_lt⟩)
    row.scope oldRow.variables_lt newRow.scopeLength oldRow.scopeLength assignment

private noncomputable def checkedRawRightAppendProgram {K : Type}
    (old suffix : List (SymPlGH.Statement.Signature K d)) :
    Program (CheckedRawCSP (languageOfList old)) (CheckedRawCSP (languageOfList (old ++ suffix)))
      (CSP.RawInstance.checkedComplexityBitEncoding (languageOfList old).toIndexedArityFamily)
      (CSP.RawInstance.checkedComplexityBitEncoding (languageOfList (old ++ suffix)).toIndexedArityFamily) := by
  let raw := Program.identity (CSP.RawInstance.checkedComplexityBitEncoding (languageOfList old).toIndexedArityFamily)
  exact {
    run := checkedRawRightAppend old suffix
    outputSize := PolynomialOutputSize.transport_encoding
      (rawFunction := raw.run) (inputMap := id) (function := checkedRawRightAppend old suffix)
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawFunction := raw.run) (inputMap := id) (function := checkedRawRightAppend old suffix)
      (fun _ => rfl) (fun _ => rfl) raw.polytime }

/-- Hardness persists when any fixed sequence of right labels is
appended. Each replayed query retains the original numeric word. -/
theorem checkedRawCSPStructuredTuringHard_rightAppend
    (P : Presentation d) (old suffix : List (SymPlGH.Statement.Signature P.K d))
    (hard : CheckedRawCSPStructuredTuringHard P (languageOfList old)) :
    CheckedRawCSPStructuredTuringHard P (languageOfList (old ++ suffix)) := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  let enc := CSP.RawInstance.checkedComplexityBitEncoding (languageOfList old).toIndexedArityFamily
  let enc' := CSP.RawInstance.checkedComplexityBitEncoding (languageOfList (old ++ suffix)).toIndexedArityFamily
  let lift : ProgramRecovery enc enc' P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (languageOfList old)) (checkedRawCSPPartition (languageOfList (old ++ suffix))) := {
    transformProgram := checkedRawRightAppendProgram old suffix
    recoverProgram := projectSecond enc P.bitEncoding
    correct := fun input => by
      rw [projectSecond_run]
      exact checkedRawRightAppend_value old suffix input }
  exact ⟨outer.compOfOracleOutputSize (lift.toStructuredFiniteQuery 0) []
    (checkedRawCSP_coordinatePolynomialOutputSize P (languageOfList (old ++ suffix)))⟩

end SymPlGH.Bridge
