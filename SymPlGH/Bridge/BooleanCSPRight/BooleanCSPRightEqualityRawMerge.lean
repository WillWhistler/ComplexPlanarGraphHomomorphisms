module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFreeVariableScalar
public import SymPlGH.Problem.CSPEncoding

/-!
# Numeric scope edit for one right-equality contraction

The candidate unrestricted CSP compiler erases the selected right
EQ₂ occurrence, redirects every occurrence of its second endpoint to
its first, and keeps the second numeric variable as an isolated slot.
The retained slot is accounted for by the exact factor in
`sum_binaryEquality_merge_keepSlot`. This file proves the raw row and
well-formedness invariants; the planar rotation splice and paid TM2
printer remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Problem

/-- Replace one numeric variable index throughout one ordered scope.
Repeated ports keep their position and multiplicity. -/
def RawConstraint.redirectVariable
    (item : RawConstraint) (first second : ℕ) : RawConstraint :=
  { item with scope :=
      item.scope.map (fun vertex =>
        if vertex = second then first else vertex) }

/-- Redirecting a variable keeps the constraint label. -/
@[simp] theorem RawConstraint.redirectVariable_label
    (item : RawConstraint) (first second : ℕ) :
    (item.redirectVariable first second).label = item.label :=
  rfl

/-- Redirecting a variable keeps the scope length. -/
@[simp] theorem RawConstraint.redirectVariable_scope_length
    (item : RawConstraint) (first second : ℕ) :
    (item.redirectVariable first second).scope.length =
      item.scope.length := by
  simp [RawConstraint.redirectVariable]

/-- Relabeling the variable names preserves an old constraint's
ordered arity and stays within the same numeric variable range. -/
theorem RawConstraint.redirectVariable_wellFormed
    (family : IndexedArityFamily) (variableCount : ℕ)
    (item : RawConstraint) (first second : ℕ)
    (hfirst : first < variableCount)
    (hwell : item.WellFormed family variableCount) :
    (item.redirectVariable first second).WellFormed
      family variableCount := by
  refine ⟨hwell.label_lt, ?_, ?_⟩
  · simpa using hwell.scopeLength
  · intro value hvalue
    obtain ⟨old, hold, hnew⟩ :=
      List.mem_map.mp hvalue
    subst value
    by_cases h : old = second
    · simpa [RawConstraint.redirectVariable, h] using hfirst
    · simpa [RawConstraint.redirectVariable, h] using
        hwell.variables_lt old hold

/-- Erase exactly one stored equality occurrence, redirect all other
scope entries and retain the declared variable count. The erased
right row can occur anywhere in the list. -/
def RawInstance.eraseEqualityKeepSlot
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) : RawInstance where
  variableCount := code.variableCount
  constraints :=
    (code.constraints.eraseIdx selected.val).map
      (fun item => item.redirectVariable first.val second.val)

/-- Erasing an equality constraint keeps the number of variables. -/
@[simp] theorem RawInstance.eraseEqualityKeepSlot_variableCount
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) :
    (code.eraseEqualityKeepSlot selected first second).variableCount =
      code.variableCount :=
  rfl

/-- Erasing an equality while keeping its slot removes one constraint. -/
@[simp] theorem RawInstance.eraseEqualityKeepSlot_constraints_length
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) :
    (code.eraseEqualityKeepSlot selected first second).constraints.length =
      code.constraints.length - 1 := by
  simp [RawInstance.eraseEqualityKeepSlot,
    List.length_eraseIdx_of_lt selected.isLt]

/-- Once the erased equality row is excluded, every surviving old
row validates against the original language after the scope edit. -/
theorem RawInstance.eraseEqualityKeepSlot_wellFormed
    (family : IndexedArityFamily)
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hsurvivor : ∀ item ∈
      code.constraints.eraseIdx selected.val,
        item.WellFormed family code.variableCount) :
    (code.eraseEqualityKeepSlot selected first second).WellFormed
      family := by
  refine ⟨?_⟩
  intro item hitem
  obtain ⟨old, hold, hnew⟩ :=
    List.mem_map.mp hitem
  subst item
  exact old.redirectVariable_wellFormed family
    code.variableCount first.val second.val
    first.isLt (hsurvivor old hold)

end SymPlGH.Problem.CSP
