module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotation
public import SymPlGH.Bridge.PlaneNumericMapTables

/-!
# Numeric right rotation ignores palette row labels

The right-side port lookup and cyclic successor use only the ordered
edge lists. This lets the exact physical right-port equation identify
the target's rotation independently of its chosen palette indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Problem.CSP

private theorem flatten_ofFn_singletons
    {α : Type} {n : ℕ} (values : Fin n → α) :
    (List.ofFn fun index => [values index]).flatten =
      List.ofFn values := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.ofFn_succ, List.flatten_cons,
        List.singleton_append]
      congr 1
      exact ih (fun index => values index.succ)

private def eraseNumericRowLabels (rows : List NumericRow) :
    List NumericRow :=
  rows.map fun row => (0, row.2)

private theorem numericPortTable_eraseLabels
    (rows : List NumericRow) :
    numericPortTable (eraseNumericRowLabels rows) =
      numericPortTable rows := by
  simp [numericPortTable, eraseNumericRowLabels,
    List.mapIdx_eq_ofFn]

private theorem numericNextPortEdge_eraseLabels
    (rows : List NumericRow)
    (record : NumericPortRecord) :
    numericNextPortEdge (eraseNumericRowLabels rows) record =
      numericNextPortEdge rows record := by
  have hrow :
      (((eraseNumericRowLabels rows)[record.2.1]?.getD
        (0, [])).2) =
      ((rows[record.2.1]?.getD (0, [])).2) := by
    simp only [eraseNumericRowLabels, List.getElem?_map]
    cases rows[record.2.1]? <;> rfl
  unfold numericNextPortEdge
  rw [hrow]

private theorem eraseNumericRowLabels_eq_of_ports
    (first second : List NumericRow)
    (hports : first.map Prod.snd = second.map Prod.snd) :
    eraseNumericRowLabels first = eraseNumericRowLabels second := by
  simp only [eraseNumericRowLabels]
  have h := congrArg (List.map fun ports : List ℕ => (0, ports)) hports
  simpa only [List.map_map, Function.comp_def] using h

/-- Right numeric rotation is determined by the port rows alone. -/
theorem numericRawRotationAtRight_congr_ports
    (first second : NumericCode)
    (hports : first.2.2.map Prod.snd = second.2.2.map Prod.snd)
    (edge : ℕ) :
    numericRawRotationAtSide true first edge =
      numericRawRotationAtSide true second edge := by
  let firstRows := first.2.2
  let secondRows := second.2.2
  have heq : eraseNumericRowLabels firstRows =
      eraseNumericRowLabels secondRows :=
    eraseNumericRowLabels_eq_of_ports firstRows secondRows hports
  have htable : numericPortTable firstRows =
      numericPortTable secondRows := by
    calc
      numericPortTable firstRows =
          numericPortTable (eraseNumericRowLabels firstRows) :=
        (numericPortTable_eraseLabels firstRows).symm
      _ = numericPortTable (eraseNumericRowLabels secondRows) := by
        rw [heq]
      _ = numericPortTable secondRows :=
        numericPortTable_eraseLabels secondRows
  let record := numericPortLookup edge (numericPortTable firstRows)
  have hnext : numericNextPortEdge firstRows record =
      numericNextPortEdge secondRows record := by
    calc
      _ = numericNextPortEdge
          (eraseNumericRowLabels firstRows) record :=
        (numericNextPortEdge_eraseLabels firstRows record).symm
      _ = numericNextPortEdge
          (eraseNumericRowLabels secondRows) record := by rw [heq]
      _ = _ := numericNextPortEdge_eraseLabels secondRows record
  unfold numericRawRotationAtSide
  simp only [ite_true]
  rw [← htable]
  exact congrArg (fun next => 2 * next + 1) hnext

/-- A numeric model retaining just the old constraint rows and
appending singleton marker rows. Labels and the left side are immaterial
to right rotation. -/
def markerRightPortModel
    (base : RawCode) (variableCount : ℕ) : NumericCode :=
  (base.edgeCount + variableCount,
    ([], base.right.map Row.toNumeric ++
      List.ofFn fun row : Fin variableCount =>
        (0, [base.edgeCount + row.val])))

/-- The model's numeric lookup records have the old constraint records
as a prefix, then one new port record per marker. -/
theorem markerRightPortModel_table
    (base : RawCode) (variableCount : ℕ) :
    numericPortTable (markerRightPortModel base variableCount).2.2 =
      numericPortTable (base.right.map Row.toNumeric) ++
        List.ofFn (fun row : Fin variableCount =>
          (base.edgeCount + row.val,
            ((base.right.length + row.val), 0))) := by
  change numericPortTable
      (base.right.map Row.toNumeric ++
        List.ofFn (fun row : Fin variableCount =>
          (0, [base.edgeCount + row.val]))) = _
  unfold numericPortTable
  rw [List.mapIdx_append, List.flatten_append]
  congr 1
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_map, List.length_ofFn]
  simp only [List.get_ofFn, Fin.val_cast]
  have hblocks :
      (List.ofFn fun row : Fin variableCount =>
        [base.edgeCount + row.val].mapIdx
          (fun port edge =>
            (edge, (row.val + base.right.length, port)))) =
        List.ofFn (fun row : Fin variableCount =>
          [(base.edgeCount + row.val,
            (base.right.length + row.val, 0))]) := by
    congr 1
    funext row
    simp
    omega
  rw [hblocks, flatten_ofFn_singletons]

private theorem numericPortLookup_append_of_mem
    (edge : ℕ) (old extra : List NumericPortRecord)
    (hmem : edge ∈ old.map Prod.fst) :
    numericPortLookup edge (old ++ extra) =
      numericPortLookup edge old := by
  have hindex : (old.map Prod.fst).idxOf edge < old.length := by
    simpa only [List.length_map] using
      (List.idxOf_lt_length_iff.mpr hmem)
  unfold numericPortLookup
  rw [List.map_append, List.idxOf_append_of_mem hmem]
  simp [List.getElem?_append, hindex]

private theorem numericNextPortEdge_append_old
    (old extra : List NumericRow)
    (record : NumericPortRecord)
    (hrow : record.2.1 < old.length) :
    numericNextPortEdge (old ++ extra) record =
      numericNextPortEdge old record := by
  unfold numericNextPortEdge
  simp [List.getElem?_append, hrow]

private theorem oldRightEdge_in_numericPortTable
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin base.edgeCount) :
    edge.val ∈
      (numericPortTable (base.right.map Row.toNumeric)).map Prod.fst := by
  let position : RowPort base.right :=
    (sidePortEquiv base.right hright).symm edge
  have hedge : edgeAt base.right position = edge :=
    (sidePortEquiv base.right hright).apply_symm_apply edge
  rw [numericPortTable_rawRows]
  apply List.mem_map.mpr
  refine ⟨(edge.val, (position.1.val, position.2.val)), ?_, rfl⟩
  apply List.mem_map.mpr
  refine ⟨position,
    mem_rowPortCandidates base.right position, ?_⟩
  simp [hedge]

/-- Appending the variable-marker rows does not change the right
successor of an old physical occurrence edge. -/
theorem markerRightPortModel_oldRight
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (variableCount : ℕ)
    (edge : Fin base.edgeCount) :
    numericRawRotationAtSide true
      (markerRightPortModel base variableCount) edge.val =
      numericRawRotationAtSide true base.toNumeric edge.val := by
  let old := base.right.map Row.toNumeric
  let extra : List NumericRow := List.ofFn fun row : Fin variableCount =>
    (0, [base.edgeCount + row.val])
  let port := (sidePortEquiv base.right hright).symm edge
  have hedge : edgeAt base.right port = edge :=
    (sidePortEquiv base.right hright).apply_symm_apply edge
  have hlookup : numericPortLookup edge.val
      (numericPortTable old) =
        (edge.val, (port.1.val, port.2.val)) := by
    simpa only [hedge] using
      (numericPortLookup_rawRows base.right hright port)
  have hrow : (numericPortLookup edge.val
      (numericPortTable old)).2.1 < old.length := by
    rw [hlookup]
    simp [old]
  have hmem := oldRightEdge_in_numericPortTable base hright edge
  unfold numericRawRotationAtSide
  simp only [ite_true]
  rw [markerRightPortModel_table,
    numericPortLookup_append_of_mem edge.val
      (numericPortTable old)
      (List.ofFn fun row : Fin variableCount =>
        (base.edgeCount + row.val,
          (base.right.length + row.val, 0))) hmem]
  change 2 * numericNextPortEdge (old ++ extra)
      (numericPortLookup edge.val (numericPortTable old)) + 1 =
    2 * numericNextPortEdge old
      (numericPortLookup edge.val (numericPortTable old)) + 1
  rw [numericNextPortEdge_append_old old extra
    (numericPortLookup edge.val (numericPortTable old)) hrow]

/-- Each appended marker edge is a singleton on the right side of the
numeric port model, including an isolated variable's marker. -/
theorem markerRightPortModel_newRight
    (base : RawCode)
    (variableCount : ℕ)
    (row : Fin variableCount) :
    numericRawRotationAtSide true
      (markerRightPortModel base variableCount)
      (base.edgeCount + row.val) =
        2 * (base.edgeCount + row.val) + 1 := by
  let old := base.right.map Row.toNumeric
  let extra : List NumericRow := List.ofFn fun index : Fin variableCount =>
    (0, [base.edgeCount + index.val])
  let expected : NumericPortRecord :=
    (base.edgeCount + row.val, (base.right.length + row.val, 0))
  have hexpected : expected ∈
      numericPortTable (markerRightPortModel base variableCount).2.2 := by
    rw [markerRightPortModel_table]
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨row, rfl⟩
  have hunique : ∀ record ∈
      numericPortTable (markerRightPortModel base variableCount).2.2,
      record.1 = base.edgeCount + row.val → record = expected := by
    intro record hmem hkey
    rw [markerRightPortModel_table] at hmem
    rcases List.mem_append.mp hmem with hold | hnew
    · rw [numericPortTable_rawRows] at hold
      obtain ⟨position, _, rfl⟩ := List.mem_map.mp hold
      have hbound : (edgeAt base.right position).val <
          base.edgeCount := (edgeAt base.right position).isLt
      omega
    · obtain ⟨index, hrecord⟩ := List.mem_ofFn.mp hnew
      subst record
      have hindex : index = row := by
        apply Fin.ext
        change base.edgeCount + index.val =
          base.edgeCount + row.val at hkey
        omega
      subst index
      rfl
  have hlookup : numericPortLookup
      (base.edgeCount + row.val)
      (numericPortTable
        (markerRightPortModel base variableCount).2.2) = expected :=
    numericPortLookup_eq_of_unique _ _ _ hexpected rfl hunique
  have hnext : numericNextPortEdge (old ++ extra) expected =
      base.edgeCount + row.val := by
    simp [numericNextPortEdge, old, extra, expected,
      row.isLt]
  unfold numericRawRotationAtSide
  simp only [ite_true]
  rw [hlookup]
  change 2 * numericNextPortEdge (old ++ extra) expected + 1 = _
  rw [hnext]

/-- The literal public target and the right-port model have identical
right rotation at every edge, using only the physical row equation. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetRightRotation_model
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (edge : ℕ) :
    numericRawRotationAtSide true
      (numbering.physicalTargetCode
        problem order palette resource).toNumeric edge =
      numericRawRotationAtSide true
        (markerRightPortModel (numbering.rawCode problem)
          (Fintype.card problem.Variable)) edge := by
  let target := numbering.physicalTargetCode
    problem order palette resource
  let base := numbering.rawCode problem
  have hrows := numbering.physical_target_right_numeric_rows
    problem order palette resource
  have hports : target.toNumeric.2.2.map Prod.snd =
      (markerRightPortModel base
        (Fintype.card problem.Variable)).2.2.map Prod.snd := by
    have hcount : (numbering.rawCode problem).edgeCount =
        Fintype.card (BooleanOccurrencePort problem) := rfl
    simpa only [target, base, markerRightPortModel,
      RawCode.toNumeric, Row.toNumeric,
      List.map_append, List.map_ofFn,
      List.map_map, Function.comp_def, hcount] using hrows
  exact numericRawRotationAtRight_congr_ports
    target.toNumeric
    (markerRightPortModel base
      (Fintype.card problem.Variable)) hports edge

/-- Every old constraint-side occurrence dart has the same canonical
right rotation successor in the base and direct target. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetRightRotation_old
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem))) :
    numericRawRotationAtSide true
      (numbering.physicalTargetCode
        problem order palette resource).toNumeric edge.val =
      numericRawRotationAtSide true
        (numbering.rawCode problem).toNumeric edge.val := by
  let base := numbering.rawCode problem
  have hedge : edge.val < base.edgeCount := edge.isLt
  have hmodel := numbering.physicalTargetRightRotation_model
    problem order palette resource edge.val
  have hbase := markerRightPortModel_oldRight base
    (numbering.rightIncidence problem)
    (Fintype.card problem.Variable) ⟨edge.val, hedge⟩
  exact hmodel.trans hbase

/-- Every new marker's canonical right rotation is a singleton,
including the marker of an isolated variable. -/
theorem BooleanCSPIncidenceCodeOrder.physicalTargetRightRotation_new
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette)
    (row : Fin (Fintype.card problem.Variable)) :
    numericRawRotationAtSide true
      (numbering.physicalTargetCode
        problem order palette resource).toNumeric
          (Fintype.card (BooleanOccurrencePort problem) + row.val) =
      2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) + 1 := by
  have hmodel := numbering.physicalTargetRightRotation_model
    problem order palette resource
      (Fintype.card (BooleanOccurrencePort problem) + row.val)
  have hnew := markerRightPortModel_newRight
    (numbering.rawCode problem)
    (Fintype.card problem.Variable) row
  exact hmodel.trans hnew

end SymPlGH.Bridge
