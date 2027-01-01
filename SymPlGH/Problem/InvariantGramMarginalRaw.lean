module

public import SymPlGH.Problem.Nonplanar.NonplanarSumFirst
public import SymPlGH.Problem.CSP
public import SymPlGH.Problem.CSPEncoding

/-!
# Numbered CSP expansion of a first-coordinate marginal

One new variable is allocated after the declared source-variable block
for each ordered constraint occurrence. The construction preserves
ordered scopes, repeated variables and isolated source variables.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators

variable {K : Type*} [Field K] {d n : ℕ}

/-- The one-table language whose signature is the first-coordinate
marginal of a fixed table. -/
def marginalOneLanguage
    (f : (Fin (n + 1) → Fin d) → K) : WeightedLanguage K d where
  signatureCount := 1
  arity := fun _ => n
  signature := fun _ => Problem.nonplanarSumFirst f

/-- The one-table language before taking the first-coordinate marginal. -/
def originalOneLanguage
    (f : (Fin (n + 1) → Fin d) → K) : WeightedLanguage K d where
  signatureCount := 1
  arity := fun _ => n + 1
  signature := fun _ => f

/-- Add one private variable for each numbered marginal occurrence and
prepend it to that occurrence's ordered scope. -/
def RawInstance.expandMarginal (code : RawInstance) : RawInstance where
  variableCount := code.variableCount + code.constraints.length
  constraints := List.ofFn fun index : Fin code.constraints.length =>
    { label := 0
      scope := (code.variableCount + index.val) ::
        (code.constraintAt index).scope }

/-- Marginal expansion adds one variable per constraint. -/
@[simp] theorem RawInstance.expandMarginal_variableCount
    (code : RawInstance) :
    code.expandMarginal.variableCount =
      code.variableCount + code.constraints.length := rfl

/-- Marginal expansion keeps the number of constraints. -/
@[simp] theorem RawInstance.expandMarginal_constraints_length
    (code : RawInstance) :
    code.expandMarginal.constraints.length =
      code.constraints.length := by
  simp [RawInstance.expandMarginal]

/-- The numbered expansion is checked over the original single-table
language whenever the marginal instance is checked. -/
theorem RawInstance.expandMarginal_wellFormed
    (f : (Fin (n + 1) → Fin d) → K)
    (code : RawInstance)
    (hwell : code.WellFormed
      (marginalOneLanguage f).toIndexedArityFamily) :
    code.expandMarginal.WellFormed
      (originalOneLanguage f).toIndexedArityFamily := by
  constructor
  intro item hmem
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
  have hsource := code.constraint_at_well_formed hwell index
  have hlength : (code.constraintAt index).scope.length = n := by
    simpa [marginalOneLanguage] using hsource.scopeLength
  refine { label_lt := ?_, scopeLength := ?_, variables_lt := ?_ }
  · simp [originalOneLanguage]
  · simpa [originalOneLanguage] using congrArg Nat.succ hlength
  · intro value hvalue
    simp only [List.mem_cons] at hvalue
    rcases hvalue with rfl | hvalue
    · simp [RawInstance.expandMarginal]
    · have hbound := hsource.variables_lt value hvalue
      simp [RawInstance.expandMarginal]
      omega

/-- The target occurrence with the same numeric index as a source
marginal occurrence. -/
def RawInstance.expandMarginalIndex
    (code : RawInstance)
    (index : Fin code.constraints.length) :
    Fin code.expandMarginal.constraints.length :=
  ⟨index.val, by simp⟩

/-- The expanded marginal constraint at the image of an index has label zero and the expanded
    scope. -/
@[simp] theorem RawInstance.expandMarginal_constraintAt
    (code : RawInstance)
    (index : Fin code.constraints.length) :
    code.expandMarginal.constraintAt
        (code.expandMarginalIndex index) =
      { label := 0
        scope := (code.variableCount + index.val) ::
          (code.constraintAt index).scope } := by
  simp [RawInstance.expandMarginalIndex, RawInstance.constraintAt,
    RawInstance.expandMarginal, Encoding.Table.entry]

/-- Split a numbered assignment into its source and private-variable
blocks. -/
def marginalNumberedAssignmentEquiv (oldCount newCount d : ℕ) :
    (Fin (oldCount + newCount) → Fin d) ≃
      (Fin oldCount → Fin d) × (Fin newCount → Fin d) :=
  (Equiv.arrowCongr
      (finSumFinEquiv (m := oldCount) (n := newCount)).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow (Fin oldCount) (Fin newCount) (Fin d))

/-- The numbered assignment equivalence reads old variables from the assignment. -/
@[simp] theorem marginalNumberedAssignmentEquiv_old
    {oldCount newCount d : ℕ}
    (assignment : Fin (oldCount + newCount) → Fin d)
    (index : Fin oldCount) :
    (marginalNumberedAssignmentEquiv oldCount newCount d
      assignment).1 index =
        assignment (Fin.castAdd newCount index) := rfl

/-- The numbered assignment equivalence reads fresh variables from the assignment. -/
@[simp] theorem marginalNumberedAssignmentEquiv_fresh
    {oldCount newCount d : ℕ}
    (assignment : Fin (oldCount + newCount) → Fin d)
    (index : Fin newCount) :
    (marginalNumberedAssignmentEquiv oldCount newCount d
      assignment).2 index =
        assignment (Fin.natAdd oldCount index) := rfl

end SymPlGH.Problem.CSP
