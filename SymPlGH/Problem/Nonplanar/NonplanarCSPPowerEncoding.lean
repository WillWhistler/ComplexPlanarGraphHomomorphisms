module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerQueries

/-!
# Checked codes for CSP power queries

Repeat the raw constraint list while retaining the variable count.
The repeated code is well formed whenever the original code is, and
its exact assignment weight is the corresponding power of the
original assignment weight. The proof uses a total local evaluator
for raw constraint records, so it includes repeated variables,
nullary constraints, isolated variables, and zero repetitions.

Bit-length and machine-time bounds for constructing these codes are
handled separately.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators

variable {R : Type*} {d : ℕ}

/-- Total evaluation of one raw constraint record. The zero branch
applies only to malformed records and disappears on checked codes. -/
def RawConstraint.weightAt [Zero R]
    (L : WeightedLanguage R d)
    (variableCount : ℕ)
    (item : RawConstraint)
    (assignment : Fin variableCount → Fin d) : R :=
  if h : item.WellFormed L.toIndexedArityFamily variableCount then
    L.signature ⟨item.label, h.label_lt⟩
      (fun port => assignment
        (Encoding.Table.boundedEntry item.scope
          h.scopeLength h.variables_lt port))
  else 0

/-- On a checked record, total raw evaluation is its native local
signature weight. -/
theorem RawConstraint.weightAt_checked [Zero R]
    (L : WeightedLanguage R d)
    (variableCount : ℕ)
    (item : RawConstraint)
    (hitem : item.WellFormed L.toIndexedArityFamily variableCount)
    (assignment : Fin variableCount → Fin d) :
    item.weightAt L variableCount assignment =
      L.signature ⟨item.label, hitem.label_lt⟩
        (fun port => assignment
          (Encoding.Table.boundedEntry item.scope
            hitem.scopeLength hitem.variables_lt port)) := by
  simp [RawConstraint.weightAt, hitem]

/-- The native assignment product of a checked CSP code is the list
product of its raw constraint-record weights. -/
theorem RawInstance.assignmentWeight_eq_rawProduct
    [CommSemiring R]
    (L : WeightedLanguage R d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) :
    (code.denoteWeighted L hwell).assignmentWeight assignment =
      (code.constraints.map
        (fun item => item.weightAt L code.variableCount assignment)).prod := by
  classical
  rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.prod_ofFn]
  unfold WeightedInstance.assignmentWeight
  apply Finset.prod_congr rfl
  intro index _
  have hitem := code.constraint_at_well_formed hwell index
  change
    L.signature (code.labelAt hwell index)
      (fun port => assignment (code.variableAt hwell index port)) =
    (code.constraintAt index).weightAt
      L code.variableCount assignment
  rw [RawConstraint.weightAt_checked L code.variableCount
    (code.constraintAt index) hitem assignment]
  rfl

/-- The raw code for the `k`-th power query contains `k` copies of
the original ordered constraint list and the same variables. -/
def RawInstance.repeatConstraints
    (code : RawInstance) (k : ℕ) : RawInstance where
  variableCount := code.variableCount
  constraints := (List.replicate k code.constraints).flatten

/-- Repeating the constraint list `k` times multiplies the number of constraints by `k`. -/
@[simp] theorem RawInstance.repeatConstraints_constraints_length
    (code : RawInstance) (k : ℕ) :
    (code.repeatConstraints k).constraints.length =
      k * code.constraints.length := by
  simp [RawInstance.repeatConstraints, List.length_flatten]

/-- Repeating the constraint list does not change the variable count. -/
@[simp] theorem RawInstance.repeatConstraints_variableCount
    (code : RawInstance) (k : ℕ) :
    (code.repeatConstraints k).variableCount = code.variableCount := rfl

/-- Repeating the constraints of a well-formed CSP instance `k` times gives a well-formed instance. -/
theorem RawInstance.repeatConstraints_wellFormed
    (code : RawInstance)
    (family : IndexedArityFamily)
    (hwell : code.WellFormed family)
    (k : ℕ) :
    (code.repeatConstraints k).WellFormed family := by
  constructor
  intro item hmem
  obtain ⟨values, hvalues, hitem⟩ := List.mem_flatten.mp hmem
  have heq : values = code.constraints :=
    (List.mem_replicate.mp hvalues).2
  subst values
  exact hwell.constraintWellFormed item hitem

end SymPlGH.Problem.CSP

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix

variable {d : ℕ}

end SymPlGH.Problem
