module

public import SymPlGH.Problem.InvariantGramCSP
public import SymPlGH.Problem.InvariantGramMarginalRaw
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Checked numeric code for two-constraint Gram expansion

Each binary graph occurrence owns one private tuple of length `m`.
The two emitted table constraints share that tuple and retain the
source endpoints in their original order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- One fixed original-table relation of arity `m + 1`. -/
def gramTableFamily (m : ℕ) : IndexedArityFamily where
  signatureCount := 1
  arity := fun _ => m + 1

/-- Private variable IDs for one source graph occurrence. -/
def gramPrivateScope (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length) : List ℕ :=
  List.ofFn fun port : Fin m =>
    (Fin.natAdd source.val.variableCount
      (finProdFinEquiv (occurrence, port))).val

/-- One printed table constraint with its endpoint followed by the
private tuple for its source graph occurrence. -/
def gramRawConstraint (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length)
    (endpoint : Fin source.val.variableCount) : RawConstraint :=
  { label := 0
    scope := endpoint.val :: gramPrivateScope m source occurrence }

/-- Source endpoint at a specified binary port. -/
def gramSourceEndpoint (source : Code)
    (occurrence : Fin source.val.constraints.length)
    (side : Fin 2) : Fin source.val.variableCount :=
  source.val.variableAt source.prop occurrence
    ⟨side.val, side.isLt⟩

/-- The two ordered constraints emitted for one source edge. -/
def gramRawPair (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length) :
    List RawConstraint :=
  [gramRawConstraint m source occurrence
      (gramSourceEndpoint source occurrence 0),
   gramRawConstraint m source occurrence
      (gramSourceEndpoint source occurrence 1)]

/-- Numeric CSP code of the two-original-constraint Gram expansion. -/
def gramExpandedRawCode (m : ℕ) (source : Code) : RawInstance where
  variableCount := source.val.variableCount +
    source.val.constraints.length * m
  constraints := List.ofFn fun slot :
    Fin (source.val.constraints.length * 2) =>
      let occurrence := (finProdFinEquiv.symm slot).1
      let side := (finProdFinEquiv.symm slot).2
      gramRawConstraint m source occurrence
        (gramSourceEndpoint source occurrence side)

/-- A row printed from one checked source endpoint has exactly the
prescribed arity and valid numeric variable indices. -/
theorem gramRawConstraint_wellFormed
    (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length)
    (endpoint : Fin source.val.variableCount) :
    (gramRawConstraint m source occurrence endpoint).WellFormed
      (gramTableFamily m)
      (source.val.variableCount +
        source.val.constraints.length * m) := by
  refine { label_lt := ?_, scopeLength := ?_, variables_lt := ?_ }
  · simp [gramRawConstraint, gramTableFamily]
  · simp [gramRawConstraint, gramPrivateScope, gramTableFamily]
  · intro value hvalue
    simp only [gramRawConstraint, List.mem_cons] at hvalue
    rcases hvalue with hendpoint | hprivate
    · subst value
      exact lt_of_lt_of_le endpoint.isLt
        (Nat.le_add_right _ _)
    · obtain ⟨port, rfl⟩ :=
        List.mem_ofFn.mp hprivate
      exact (Fin.natAdd source.val.variableCount
        (finProdFinEquiv (occurrence, port))).isLt

/-- Every emitted occurrence is checked, including source loops,
repeated edges and isolated source variables. -/
theorem gramExpandedRawCode_wellFormed
    (m : ℕ) (source : Code) :
    (gramExpandedRawCode m source).WellFormed
      (gramTableFamily m) := by
  constructor
  intro item hmem
  obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp hmem
  exact gramRawConstraint_wellFormed m source
    (finProdFinEquiv.symm slot).1
    (gramSourceEndpoint source
      (finProdFinEquiv.symm slot).1
      (finProdFinEquiv.symm slot).2)

/-- Checked target code of the Gram expansion. -/
def gramExpandedCode (m : ℕ) (source : Code) :
    RawInstance.CheckedInstance (gramTableFamily m) :=
  ⟨gramExpandedRawCode m source,
    gramExpandedRawCode_wellFormed m source⟩

/-- The output has exactly two table occurrences per source edge. -/
@[simp] theorem gramExpandedRawCode_constraints_length
    (m : ℕ) (source : Code) :
    (gramExpandedRawCode m source).constraints.length =
      source.val.constraints.length * 2 := by
  simp [gramExpandedRawCode]

/-- Read one numbered table occurrence from the output code. -/
@[simp] theorem gramExpandedRawCode_constraintAt
    (m : ℕ) (source : Code)
    (slot : Fin (source.val.constraints.length * 2)) :
    (gramExpandedRawCode m source).constraintAt
        ⟨slot.val, by simp [gramExpandedRawCode]⟩ =
      gramRawConstraint m source
        (finProdFinEquiv.symm slot).1
        (gramSourceEndpoint source
          (finProdFinEquiv.symm slot).1
          (finProdFinEquiv.symm slot).2) := by
  simp [RawInstance.constraintAt, gramExpandedRawCode,
    Encoding.Table.entry]

/-- The fixed one-table weighted language of the Gram expansion. -/
def gramTableLanguage {K : Type*} {d m : ℕ}
    (f : (Fin (m + 1) → Fin d) → K) : WeightedLanguage K d where
  signatureCount := 1
  arity := fun _ => m + 1
  signature := fun _ => f

/-- The Gram table language has the Gram table arity family. -/
@[simp] theorem gramTableLanguage_family
    {K : Type*} {d m : ℕ}
    (f : (Fin (m + 1) → Fin d) → K) :
    (gramTableLanguage f).toIndexedArityFamily =
      gramTableFamily m := rfl

/-- Split numbered target assignments into old vertices and one
private tuple for each source edge occurrence. -/
def gramNumberedAssignmentEquiv
    (oldCount edgeCount m d : ℕ) :
    (Fin (oldCount + edgeCount * m) → Fin d) ≃
      (Fin oldCount → Fin d) ×
        (Fin edgeCount → Fin m → Fin d) :=
  (marginalNumberedAssignmentEquiv oldCount (edgeCount * m) d).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.arrowCongr
          (finProdFinEquiv (m := edgeCount) (n := m)).symm
          (Equiv.refl _)).trans
        (Equiv.curry (Fin edgeCount) (Fin m) (Fin d))))

/-- The numbered Gram assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem gramNumberedAssignmentEquiv_old
    {oldCount edgeCount m d : ℕ}
    (assignment : Fin (oldCount + edgeCount * m) → Fin d)
    (vertex : Fin oldCount) :
    (gramNumberedAssignmentEquiv oldCount edgeCount m d
      assignment).1 vertex =
        assignment (Fin.castAdd (edgeCount * m) vertex) := rfl

/-- The numbered Gram assignment equivalence reads private ports from the assignment. -/
@[simp] theorem gramNumberedAssignmentEquiv_private
    {oldCount edgeCount m d : ℕ}
    (assignment : Fin (oldCount + edgeCount * m) → Fin d)
    (occurrence : Fin edgeCount) (port : Fin m) :
    (gramNumberedAssignmentEquiv oldCount edgeCount m d
      assignment).2 occurrence port =
        assignment (Fin.natAdd oldCount
          (finProdFinEquiv (occurrence, port))) := rfl

end SymPlGH.Problem.GraphMatrix
