module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMerge
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Exact local weight under a numeric equality scope merge

The raw edit replaces the second endpoint by the first in every
ordered scope. At each surviving checked row this has exactly the
same weight as evaluating the old row on the redirected assignment.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Problem

variable {K : Type} [CommSemiring K]

/-- The raw scope edit and assignment redirection agree at every
ordered port, including repeated occurrences of the second variable. -/
theorem RawConstraint.redirectVariable_port
    (family : IndexedArityFamily) (variableCount : ℕ)
    (item : RawConstraint) (first second : Fin variableCount)
    (hwell : item.WellFormed family variableCount)
    (port : Fin (family.arity ⟨item.label, hwell.label_lt⟩)) :
    let hnew := item.redirectVariable_wellFormed family
      variableCount first.val second.val first.isLt hwell
    Encoding.Table.boundedEntry
        (item.redirectVariable first.val second.val).scope
        hnew.scopeLength hnew.variables_lt port =
      if Encoding.Table.boundedEntry item.scope
          hwell.scopeLength hwell.variables_lt port = second
      then first
      else Encoding.Table.boundedEntry item.scope
        hwell.scopeLength hwell.variables_lt port := by
  dsimp
  apply Fin.ext
  simp [Encoding.Table.boundedEntry,
    Encoding.Table.entry, RawConstraint.redirectVariable,
    Fin.ext_iff]
  split_ifs <;> rfl

/-- Every checked local factor is preserved by the numeric scope
edit after redirecting assignments from the second endpoint to the
first. -/
theorem RawConstraint.redirectVariable_weightAt
    (L : WeightedLanguage K 2) (variableCount : ℕ)
    (item : RawConstraint) (first second : Fin variableCount)
    (hwell : item.WellFormed L.toIndexedArityFamily variableCount)
    (assignment : Fin variableCount → Fin 2) :
    (item.redirectVariable first.val second.val).weightAt
        L variableCount assignment =
      item.weightAt L variableCount
        (SymPlGH.Bridge.mergeAssignmentKeepSlot
          first second assignment) := by
  let hnew := item.redirectVariable_wellFormed
    L.toIndexedArityFamily variableCount
    first.val second.val first.isLt hwell
  rw [RawConstraint.weightAt_checked L variableCount
      (item.redirectVariable first.val second.val) hnew assignment,
    RawConstraint.weightAt_checked L variableCount
      item hwell
      (SymPlGH.Bridge.mergeAssignmentKeepSlot
        first second assignment)]
  simp only [RawConstraint.redirectVariable_label]
  congr 1
  funext port
  have hport := item.redirectVariable_port
    L.toIndexedArityFamily variableCount first second hwell port
  calc
    assignment (Encoding.Table.boundedEntry
        (item.redirectVariable first.val second.val).scope
        hnew.scopeLength hnew.variables_lt port) =
      assignment (if Encoding.Table.boundedEntry item.scope
          hwell.scopeLength hwell.variables_lt port = second
        then first else Encoding.Table.boundedEntry item.scope
          hwell.scopeLength hwell.variables_lt port) :=
        congrArg assignment hport
    _ = SymPlGH.Bridge.mergeAssignmentKeepSlot
        first second assignment
          (Encoding.Table.boundedEntry item.scope
            hwell.scopeLength hwell.variables_lt port) := by
      dsimp [SymPlGH.Bridge.mergeAssignmentKeepSlot]
      split_ifs <;> rfl

end SymPlGH.Problem.CSP
