module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalBaseIncidencePrinter
public import Mathlib.Data.List.NodupEquivFin

/-!
# Local CSP incidence order from physical variable rotations

Each physically encoded variable row lists row-major occurrence IDs in
cyclic order. A validity certificate says that it contains exactly the
occurrences incident to that variable, without repetitions. The list
equivalence then determines the local-index equivalence used by the
semantic incidence numbering. Planarity is a separate condition on the
resulting map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.CSP

variable {R : Type}
    (problem : WeightedInstance R 2)
    (variableIndex : problem.Variable ≃ Fin (Fintype.card problem.Variable))
    (occurrenceIndex : BooleanOccurrencePort problem ≃
      Fin (Fintype.card (BooleanOccurrencePort problem)))
    (rows : List (List ℕ))

/-- The physical rotation rows are a complete, repetition-free listing of
the occurrence IDs at each semantic variable. The existential typed row is
uniquely determined by its numeric IDs; it has no encoded payload. -/
structure BooleanCSPPhysicalVariableRotationsValid : Prop where
  rowCount : rows.length = Fintype.card problem.Variable
  rowWitness : ∀ v : problem.Variable,
    ∃ typed : List {port : BooleanOccurrencePort problem //
        port.variable problem = v},
      typed.Nodup ∧
      (∀ port, port ∈ typed) ∧
      typed.map (fun port => (occurrenceIndex port.1).val) =
        rows.get (Fin.cast rowCount.symm (variableIndex v))

namespace BooleanCSPPhysicalVariableRotationsValid

variable (valid : BooleanCSPPhysicalVariableRotationsValid problem
    variableIndex occurrenceIndex rows)

noncomputable def typedRow (v : problem.Variable) :
    List {port : BooleanOccurrencePort problem //
      port.variable problem = v} :=
  Classical.choose (valid.rowWitness v)

theorem typedRow_nodup (v : problem.Variable) :
    (valid.typedRow problem variableIndex occurrenceIndex rows v).Nodup :=
  (Classical.choose_spec (valid.rowWitness v)).1

theorem typedRow_complete (v : problem.Variable)
    (port : {port : BooleanOccurrencePort problem //
      port.variable problem = v}) :
    port ∈ valid.typedRow problem variableIndex occurrenceIndex rows v :=
  (Classical.choose_spec (valid.rowWitness v)).2.1 port

private theorem typedRow_numeric (v : problem.Variable) :
    (valid.typedRow problem variableIndex occurrenceIndex rows v).map
        (fun port => (occurrenceIndex port.1).val) =
      rows.get (Fin.cast valid.rowCount.symm (variableIndex v)) :=
  (Classical.choose_spec (valid.rowWitness v)).2.2

noncomputable def typedRowEquiv (v : problem.Variable) :
    Fin (valid.typedRow problem variableIndex occurrenceIndex rows v).length ≃
      {port : BooleanOccurrencePort problem //
        port.variable problem = v} :=
  List.Nodup.getEquivOfForallMemList _
    (valid.typedRow_nodup problem variableIndex occurrenceIndex rows v)
    (valid.typedRow_complete problem variableIndex occurrenceIndex rows v)

theorem typedRow_length (v : problem.Variable) :
    (valid.typedRow problem variableIndex occurrenceIndex rows v).length =
      Fintype.card {port : BooleanOccurrencePort problem //
        port.variable problem = v} := by
  have hcard := Fintype.card_congr
    (valid.typedRowEquiv problem variableIndex occurrenceIndex rows v)
  simpa only [Fintype.card_fin] using hcard

/-- The rank of a physical occurrence ID in its variable's cyclic row is
the canonical local port index. -/
noncomputable def localIndex (v : problem.Variable) :
    {port : BooleanOccurrencePort problem //
        port.variable problem = v} ≃
      Fin (Fintype.card {port : BooleanOccurrencePort problem //
        port.variable problem = v}) :=
  (valid.typedRowEquiv problem variableIndex occurrenceIndex rows v).symm.trans
    (finCongr (valid.typedRow_length problem variableIndex
      occurrenceIndex rows v))

/-- The occurrence at a local rank has the corresponding numeric index. -/
theorem localIndex_symm_numeric (v : problem.Variable)
    (rank : Fin (Fintype.card {port : BooleanOccurrencePort problem //
      port.variable problem = v})) :
    (occurrenceIndex
      ((valid.localIndex problem variableIndex occurrenceIndex rows v).symm
        rank).1).val =
      (occurrenceIndex
        ((valid.typedRow problem variableIndex occurrenceIndex rows v).get
          (Fin.cast
            (valid.typedRow_length problem variableIndex occurrenceIndex rows v).symm
            rank)).1).val := by
  rfl

/-- Reading every local port of the reconstructed order gives exactly the
physically encoded cyclic occurrence-ID row. -/
theorem local_numeric_row (v : problem.Variable) :
    List.ofFn (fun rank : Fin (Fintype.card
        {port : BooleanOccurrencePort problem //
          port.variable problem = v}) =>
      (occurrenceIndex
        ((valid.localIndex problem variableIndex occurrenceIndex rows v).symm
          rank).1).val) =
      rows.get (Fin.cast valid.rowCount.symm (variableIndex v)) := by
  let typed := valid.typedRow problem variableIndex occurrenceIndex rows v
  let hlen := valid.typedRow_length problem variableIndex occurrenceIndex rows v
  let numeric := fun port : {port : BooleanOccurrencePort problem //
      port.variable problem = v} => (occurrenceIndex port.1).val
  calc
    _ = List.ofFn (fun rank : Fin typed.length =>
        numeric (typed.get rank)) := by
      rw [List.ofFn_congr hlen.symm]
      apply List.ofFn_inj.mpr
      funext rank
      have h := valid.localIndex_symm_numeric problem variableIndex
        occurrenceIndex rows v (Fin.cast hlen rank)
      simpa [Fin.cast] using h
    _ = typed.map numeric := by
      calc
        _ = List.ofFn (numeric ∘ typed.get) := rfl
        _ = (List.ofFn typed.get).map numeric := List.map_ofFn.symm
        _ = typed.map numeric := by rw [List.ofFn_get]
    _ = _ := valid.typedRow_numeric problem variableIndex
      occurrenceIndex rows v

/-- The physical rows determine every local-order equivalence in the
semantic incidence numbering. Constraint numbering remains an independent
choice; the numeric CSP pipeline uses its row-major choice. -/
noncomputable def numbering
    (constraintIndex : problem.Constraint ≃
      Fin (Fintype.card problem.Constraint)) :
    BooleanCSPIncidenceCodeOrder problem where
  variableIndex := variableIndex
  constraintIndex := constraintIndex
  occurrenceIndex := occurrenceIndex
  localIndex := valid.localIndex problem variableIndex occurrenceIndex rows

/-- The public base code built from the reconstructed local equivalences
has precisely the variable-side port rows supplied in the physical word. -/
theorem numbering_leftNumericRows
    (constraintIndex : problem.Constraint ≃
      Fin (Fintype.card problem.Constraint)) :
    ((valid.numbering problem variableIndex occurrenceIndex rows
      constraintIndex).rawCode problem).left.map
        (fun row => row.ports.map Fin.val) = rows := by
  simp only [BooleanCSPIncidenceCodeOrder.rawCode,
    List.map_ofFn]
  have hrows :
      List.ofFn (fun row : Fin (Fintype.card problem.Variable) =>
        rows.get (Fin.cast valid.rowCount.symm row)) = rows := by
    rw [List.ofFn_congr valid.rowCount.symm]
    simp [Fin.cast]
  conv_rhs => rw [← hrows]
  congr 1
  funext row
  have hlocal := valid.local_numeric_row problem variableIndex
    occurrenceIndex rows (variableIndex.symm row)
  convert hlocal using 1
  · simp [BooleanCSPIncidenceCodeOrder.variableArity,
      BooleanCSPPhysicalVariableRotationsValid.numbering,
      List.map_ofFn, Function.comp_def]
    funext rank
    rfl
  · simp [Equiv.apply_symm_apply]

/-- The standard TM2 base-incidence printer uses exactly these
physical rows. The edge-count and constraint-row hypotheses are separate
numeric source checks; planarity is not inferred from them. -/
theorem physicalBaseWordProgram_exact
    [CommSemiring R]
    (constraintIndex : problem.Constraint ≃
      Fin (Fintype.card problem.Constraint))
    (code : RawInstance)
    (hcount : code.scopeEntryCount =
      ((valid.numbering problem variableIndex occurrenceIndex rows
        constraintIndex).rawCode problem).edgeCount)
    (hright :
      (code.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range code.scopeEntryCount) =
        ((valid.numbering problem variableIndex occurrenceIndex rows
          constraintIndex).rawCode problem).right.map
            (fun row => row.ports.map Fin.val)) :
    physicalBooleanCSPBaseWordProgram.run (code, rows) =
      encodeRawCode ((valid.numbering problem variableIndex
        occurrenceIndex rows constraintIndex).rawCode problem) := by
  apply physicalBooleanCSPBaseWordProgram_exact problem
    (valid.numbering problem variableIndex occurrenceIndex rows
      constraintIndex) (code, rows)
  exact {
    edgeCount := hcount
    variableRows := (valid.numbering_leftNumericRows problem
      variableIndex occurrenceIndex rows constraintIndex).symm
    constraintRows := hright }

end BooleanCSPPhysicalVariableRotationsValid

end SymPlGH.Bridge
