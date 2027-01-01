module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordCanonicalMap
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Source.Map.MapPairChordPath
public import SymPlGH.Problem.CSPEncoding
/-!
# Numeric and official-code roundtrip for one pair chord

The appended numeric CSP occurrence uses the two named variable rows.
The standard physical incidence printer reconstructs exactly the
explicit enlarged `RawCode`. For a fixed appended pair table, accepted
well-formedness and rotation checks identify that code with
`rawIncidenceExpectedCode`.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The right rows of a raw planar incidence source list the scope-port numbers of the constraints
    in order. -/
theorem FixedLanguageRawPlanarIncidenceSource.rightRows_scopeIDs
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2.right.map (fun row => row.ports.map Fin.val) =
      (input.val.1.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range input.val.1.scopeEntryCount) := by
  let code := input.val.1
  let rows := (rawIncidenceCSPPhysicalWordProgram.run input.val).2
  let numbering := physicalRawVariableRotationNumbering language code
    input.property.wellFormed rows
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      language code input.property.wellFormed rows).mp
        input.property.rotationAccepted)
  have hright := rawInstanceRowMajorNumbering_constraintRows
    language code input.property.wellFormed numbering
  have heq :
      ((rawInstanceRowMajorNumbering language code input.property.wellFormed
        numbering).rawCode
          (code.denoteWeighted language input.property.wellFormed)).right =
        (numbering.rawCode
          (code.denoteWeighted language input.property.wellFormed)).right := rfl
  rw [heq] at hright
  rw [input.property.codeMatches]
  exact hright.symm

/-- The number of scope entries of the CSP equals the number of edges of its incidence code. -/
theorem FixedLanguageRawPlanarIncidenceSource.scopeEntryCount_eq_edgeCount
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.1.scopeEntryCount = input.val.2.edgeCount := by
  let code := input.val.1
  let rows := (rawIncidenceCSPPhysicalWordProgram.run input.val).2
  let numbering := physicalRawVariableRotationNumbering language code
    input.property.wellFormed rows
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      language code input.property.wellFormed rows).mp
        input.property.rotationAccepted)
  have h := rawInstance_scopeEntryCount_eq_baseEdgeCount
    language code input.property.wellFormed numbering
  rw [input.property.codeMatches]
  exact h

private theorem splitLengths_append {α : Type}
    (lengths extra : List ℕ) (values : List α) :
    (lengths ++ extra).splitLengths values =
      lengths.splitLengths values ++
        extra.splitLengths (values.drop lengths.sum) := by
  induction lengths generalizing values with
  | nil => simp
  | cons n ns ih =>
      simp only [List.cons_append, List.splitLengths_cons,
        List.sum_cons, List.cons_append]
      rw [ih]
      simp [List.drop_drop]

/-- Every left row of a raw planar incidence source has label zero. -/
theorem FixedLanguageRawPlanarIncidenceSource.leftLabels_zero
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ∀ row ∈ input.val.2.left, row.label = 0 := by
  rw [input.property.codeMatches]
  unfold rawIncidenceExpectedCode BooleanCSPIncidenceCodeOrder.rawCode
  intro row hrow
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
  rfl

/-- Every right row of a raw planar incidence source has label zero. -/
theorem FixedLanguageRawPlanarIncidenceSource.rightLabels_zero
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ∀ row ∈ input.val.2.right, row.label = 0 := by
  rw [input.property.codeMatches]
  unfold rawIncidenceExpectedCode BooleanCSPIncidenceCodeOrder.rawCode
  intro row hrow
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
  rfl

private theorem pairChordInsertRow_labels
    {e : ℕ} (rows : List (Row e)) (row : Fin rows.length)
    (after : ℕ) (edge : Fin e) :
    (pairChordInsertRow rows row after edge).map Row.label =
      rows.map Row.label := by
  simp only [pairChordInsertRow, List.map_set]
  have h : (rows.get row).label = (rows.map Row.label)[row.val] := by
    simp [List.get_eq_getElem]
  rw [h]
  exact List.set_getElem_self (as := rows.map Row.label) (i := row.val)
    (by simp [row.isLt])

/-- The pair chord code keeps the left labels of the base code. -/
theorem PairChordSelectedRows.leftLabels_eq_base
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.rawCode.left.map Row.label = base.left.map Row.label := by
  change sites.extendedLeftRows.map Row.label = _
  unfold PairChordSelectedRows.extendedLeftRows
  rw [pairChordInsertRow_labels, pairChordInsertRow_labels]
  simp [pairChordLiftedLeftRows]

/-- After inserting a pair chord, every left row still has label zero. -/
theorem PairChordSelectedRows.leftLabels_zero
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (sites : PairChordSelectedRows input.val.2) :
    ∀ row ∈ sites.rawCode.left, row.label = 0 := by
  intro row hrow
  have hm : row.label ∈ sites.rawCode.left.map Row.label :=
    List.mem_map_of_mem hrow
  rw [sites.leftLabels_eq_base] at hm
  obtain ⟨old, hold, hvalue⟩ := List.mem_map.mp hm
  exact hvalue.symm.trans (input.leftLabels_zero P language old hold)

/-- After inserting a pair chord, every right row still has label zero. -/
theorem PairChordSelectedRows.rightLabels_zero
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (sites : PairChordSelectedRows input.val.2) :
    ∀ row ∈ sites.rawCode.right, row.label = 0 := by
  intro row hrow
  change row ∈
    (input.val.2.right.map fun old =>
      ({ label := old.label
         ports := old.ports.map (pairChordOldEdge input.val.2) } :
        Row (input.val.2.edgeCount + 2))) ++
      [{ label := 0
         ports := [pairChordFirstEdge input.val.2,
           pairChordSecondEdge input.val.2] }] at hrow
  rcases List.mem_append.mp hrow with hold | hnew
  · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hold
    exact input.rightLabels_zero P language old hmem
  · have hsingle := List.mem_singleton.mp hnew
    subst row
    rfl

/-- The number of left rows of a planar incidence source is the number of variables. -/
theorem FixedLanguageRawPlanarIncidenceSource.left_length_eq_variableCount
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2.left.length = input.val.1.variableCount := by
  rw [input.property.codeMatches]
  simp [rawIncidenceExpectedCode,
    BooleanCSPIncidenceCodeOrder.rawCode,
    RawInstance.denoteWeighted]
  exact Fintype.card_fin _

/-- First selected variable index in the numeric CSP. -/
def PairChordSelectedRows.firstVariable
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (sites : PairChordSelectedRows input.val.2) :
    Fin input.val.1.variableCount :=
  Fin.cast (input.left_length_eq_variableCount P language) sites.firstRow

/-- Second selected variable index in the numeric CSP. -/
def PairChordSelectedRows.secondVariable
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (sites : PairChordSelectedRows input.val.2) :
    Fin input.val.1.variableCount :=
  Fin.cast (input.left_length_eq_variableCount P language) sites.secondRow

end SymPlGH.Bridge
