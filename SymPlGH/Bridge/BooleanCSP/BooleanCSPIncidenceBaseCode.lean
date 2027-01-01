module

public import SymPlGH.Problem.BooleanCSPNumericIncidenceSize
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidencePublic
public import SymPlGH.Encoding.FiniteSigmaEnumeration

/-!
# Numbered occurrence-incidence code for a Boolean CSP

The source incidence graph has one edge per literal constraint port.
Its variable-vertex rotations are supplied by local cyclic orders;
constraint-vertex rotations use the original ordered CSP ports.  An
isolated variable has an empty row.  The row labels here are dummy
geometry labels; fixed-palette realization is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)

/-- Numeric enumerations and the cyclic order at each variable of a
supplied planar CSP incidence embedding. -/
structure BooleanCSPIncidenceCodeOrder where
  variableIndex : problem.Variable ≃ Fin (Fintype.card problem.Variable)
  constraintIndex :
    problem.Constraint ≃ Fin (Fintype.card problem.Constraint)
  occurrenceIndex :
    BooleanOccurrencePort problem ≃
      Fin (Fintype.card (BooleanOccurrencePort problem))
  localIndex : (v : problem.Variable) →
    {port : BooleanOccurrencePort problem // port.variable problem = v} ≃
      Fin (Fintype.card
        {port : BooleanOccurrencePort problem // port.variable problem = v})

/-- The ordered number of occurrence ports at one variable vertex. -/
def BooleanCSPIncidenceCodeOrder.variableArity
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Variable)) : ℕ :=
  Fintype.card {port : BooleanOccurrencePort problem //
    port.variable problem = numbering.variableIndex.symm row}

/-- The ordered number of ports at one constraint vertex. -/
def BooleanCSPIncidenceCodeOrder.constraintArity
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Constraint)) : ℕ :=
  problem.arity (numbering.constraintIndex.symm row)

/-- Geometry-only public code for the occurrence-incidence graph. -/
noncomputable def BooleanCSPIncidenceCodeOrder.rawCode
    (numbering : BooleanCSPIncidenceCodeOrder problem) : RawCode where
  edgeCount := Fintype.card (BooleanOccurrencePort problem)
  left := List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
    { label := 0
      ports := List.ofFn fun port : Fin (numbering.variableArity problem row) =>
        numbering.occurrenceIndex
          ((numbering.localIndex
            (numbering.variableIndex.symm row)).symm port).1 }
  right := List.ofFn fun row : Fin (Fintype.card problem.Constraint) =>
    { label := 0
      ports := List.ofFn fun port : Fin (numbering.constraintArity problem row) =>
        numbering.occurrenceIndex
          ⟨numbering.constraintIndex.symm row, port⟩ }

/-- The right row-major positions enumerate occurrence wires once. -/
noncomputable def BooleanCSPIncidenceCodeOrder.rightPositionEquiv
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (Σ row : Fin (Fintype.card problem.Constraint),
      Fin (numbering.constraintArity problem row)) ≃
      Fin (Fintype.card (BooleanOccurrencePort problem)) :=
  (Equiv.sigmaCongrLeft numbering.constraintIndex.symm).trans
    numbering.occurrenceIndex

omit [CommSemiring R] in
/-- Each occurrence edge appears once on the constraint side, even
when several ports name the same CSP variable. -/
theorem BooleanCSPIncidenceCodeOrder.rightIncidence
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (edge : Fin (numbering.rawCode problem).edgeCount) :
    (sidePorts (numbering.rawCode problem).right).count edge = 1 := by
  have hcount := SymPlGH.Encoding.count_flatten_of_sigma_equiv
    (numbering.constraintArity problem)
    (numbering.rightPositionEquiv problem) edge
  have hnumbering
      (row : Fin (Fintype.card problem.Constraint))
      (port : Fin (numbering.constraintArity problem row)) :
      (numbering.rightPositionEquiv problem) ⟨row, port⟩ =
        numbering.occurrenceIndex
          ⟨numbering.constraintIndex.symm row, port⟩ := rfl
  have hports :
      sidePorts (numbering.rawCode problem).right =
        (List.ofFn fun row : Fin (Fintype.card problem.Constraint) =>
          List.ofFn fun port : Fin (numbering.constraintArity problem row) =>
            (numbering.rightPositionEquiv problem) ⟨row, port⟩).flatten := by
    simp [sidePorts, BooleanCSPIncidenceCodeOrder.rawCode,
      hnumbering,
      List.flatMap, List.map_ofFn, Function.comp_def]
  rw [hports]
  exact hcount

/-- The left row-major positions enumerate occurrence wires once,
regardless of repeated variable names in one constraint. -/
noncomputable def BooleanCSPIncidenceCodeOrder.leftPositionEquiv
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (Σ row : Fin (Fintype.card problem.Variable),
      Fin (numbering.variableArity problem row)) ≃
      Fin (Fintype.card (BooleanOccurrencePort problem)) :=
  ((Equiv.sigmaCongrRight fun row =>
      (numbering.localIndex
        (numbering.variableIndex.symm row)).symm).trans
    (Equiv.sigmaCongrLeft
      (β := fun v : problem.Variable =>
        {port : BooleanOccurrencePort problem //
          port.variable problem = v})
      numbering.variableIndex.symm)).trans
      ((Equiv.sigmaFiberEquiv
        (BooleanOccurrencePort.variable problem)).trans
          numbering.occurrenceIndex)

omit [CommSemiring R] in
/-- Each occurrence edge appears once on the variable side. -/
theorem BooleanCSPIncidenceCodeOrder.leftIncidence
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (edge : Fin (numbering.rawCode problem).edgeCount) :
    (sidePorts (numbering.rawCode problem).left).count edge = 1 := by
  have hcount := SymPlGH.Encoding.count_flatten_of_sigma_equiv
    (numbering.variableArity problem)
    (numbering.leftPositionEquiv problem) edge
  have hnumbering
      (row : Fin (Fintype.card problem.Variable))
      (port : Fin (numbering.variableArity problem row)) :
      (numbering.leftPositionEquiv problem) ⟨row, port⟩ =
        numbering.occurrenceIndex
          ((numbering.localIndex
            (numbering.variableIndex.symm row)).symm port).1 := rfl
  have hports :
      sidePorts (numbering.rawCode problem).left =
        (List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
          List.ofFn fun port : Fin (numbering.variableArity problem row) =>
            (numbering.leftPositionEquiv problem) ⟨row, port⟩).flatten := by
    simp [sidePorts, BooleanCSPIncidenceCodeOrder.rawCode,
      hnumbering, List.flatMap, List.map_ofFn, Function.comp_def]
  rw [hports]
  exact hcount

omit [CommSemiring R] in
/-- The base public code has one edge per ordered constraint port. -/
theorem BooleanCSPIncidenceCodeOrder.edgeCount
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (numbering.rawCode problem).edgeCount =
      ∑ constraint : problem.Constraint, problem.arity constraint := by
  classical
  simp [BooleanCSPIncidenceCodeOrder.rawCode,
    BooleanOccurrencePort, Fintype.card_sigma]

omit [CommSemiring R] in
/-- The base code has exactly the variable and constraint rows, including
empty rows for isolated variables and nullary constraints. -/
theorem BooleanCSPIncidenceCodeOrder.rowCounts
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (numbering.rawCode problem).left.length =
        Fintype.card problem.Variable ∧
      (numbering.rawCode problem).right.length =
        Fintype.card problem.Constraint := by
  simp [BooleanCSPIncidenceCodeOrder.rawCode]

omit [CommSemiring R] in
/-- The canonical dart rotation of the numbered incidence code advances
through precisely the supplied local cyclic orders. -/
theorem BooleanCSPIncidenceCodeOrder.canonical_rotation_matches
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    RotationMatches (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem)) :=
  canonicalRotation_matches (numbering.rawCode problem)
    (numbering.leftIncidence problem)
    (numbering.rightIncidence problem)

omit [CommSemiring R] in
/-- In the dimension-witnessed numeric CSP, the concrete base code has
exactly the number of literal scope entries stored in the source. -/
theorem BooleanCSPIncidenceCodeOrder.numeric_edge_count
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    (numbering.rawCode (code.denoteWeighted language hwell)).edgeCount =
      code.scopeEntryCount := by
  rw [numbering.edgeCount]
  change (∑ index : Fin code.constraints.length,
    language.arity (code.labelAt hwell index)) = _
  unfold RawInstance.scopeEntryCount
  conv_rhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro index _
  exact (code.constraint_at_well_formed hwell index).scopeLength.symm

end SymPlGH.Bridge
