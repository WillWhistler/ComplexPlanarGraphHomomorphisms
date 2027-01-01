module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationChecker
public import SymPlGH.Statement.EncodingSize

/-!
# Physical rotation coverage from complete incidence

For a complete bipartite incidence code, each typed edge occurs once on
the left shore. Projecting the physical rows to numeric occurrence IDs
therefore gives the checker its unique-coverage condition. The remaining
scan checks that each occurrence belongs to the variable row containing
its edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

private theorem rotationIds_eq_flatten
    (rows : List (List ℕ)) :
    (nestedFramedPositions rows).map
      (fun triple => triple.2.2) = rows.flatten := by
  rw [nestedFramedPositions, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp

private theorem rawLeftRows_flatten (raw : RawCode) :
    (raw.left.map (fun row => row.ports.map Fin.val)).flatten =
      (sidePorts raw.left).map Fin.val := by
  simp [sidePorts, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def]

/-- An accepted physical rotation table assigns every listed occurrence
to the CSP variable named by its source scope entry. -/
theorem physicalRawRotationScan_of_accepted
    (code : RawInstance) (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true)
    (i : ℕ) (hi : i < rows.length) (id : ℕ)
    (hmem : id ∈ rows[i]) :
    code.scopeOccurrenceRow[id]? = some i := by
  have hscan := ((physicalRawRotationValidityProgram_eq_true_iff
    code rows).mp haccepted).2.1
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
  have hinner : (i, (j.val, id)) ∈
      (rows[i].mapIdx fun entryIndex entry =>
        (i, (entryIndex, entry))) := by
    apply List.mem_mapIdx.mpr
    refine ⟨j.val, j.isLt, ?_⟩
    simpa only [List.get_eq_getElem] using
      congrArg (fun value => (i, (j.val, value))) hj
  have houter :
      (rows[i].mapIdx fun entryIndex entry =>
        (i, (entryIndex, entry))) ∈
      (rows.mapIdx fun rowIndex row =>
        row.mapIdx fun entryIndex entry =>
          (rowIndex, (entryIndex, entry))) := by
    apply List.mem_mapIdx.mpr
    exact ⟨i, hi, rfl⟩
  exact hscan (i, (j.val, id))
    (List.mem_flatten.mpr ⟨_, houter, hinner⟩)

/-- Complete left incidence supplies the physical checker's unique
occurrence coverage once the CSP's scope count equals the edge count. -/
theorem rawRotationCoverage_of_completeIncidence
    (code : RawInstance) (raw : RawCode)
    (hsize : code.scopeOccurrenceRow.length = raw.edgeCount)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1) :
    ∀ id ∈ List.range code.scopeOccurrenceRow.length,
      (((nestedFramedPositions
        (raw.left.map (fun row => row.ports.map Fin.val))).map
          (fun triple => triple.2.2)).filter
            fun value => id = value).length = 1 := by
  intro id hid
  have hlt : id < raw.edgeCount := by
    simpa [hsize] using hid
  let edge : Fin raw.edgeCount := ⟨id, hlt⟩
  have hcount := hleft edge
  have hcount' : ((sidePorts raw.left).map Fin.val).count id = 1 :=
    (List.count_map_of_injective (sidePorts raw.left)
      Fin.val Fin.val_injective edge).trans hcount
  rw [rotationIds_eq_flatten, rawLeftRows_flatten]
  simpa [List.count_eq_length_filter, beq_eq_decide,
    eq_comm] using hcount'

/-- A complete incidence code needs only the per-entry scope-to-variable
scan for the physical CSP rotation checker to accept. -/
theorem physicalRawRotationValidity_of_completeScan
    (code : RawInstance) (raw : RawCode)
    (hrows : raw.left.length = code.variableCount)
    (hsize : code.scopeOccurrenceRow.length = raw.edgeCount)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hscan : ∀ triple ∈ nestedFramedPositions
      (raw.left.map (fun row => row.ports.map Fin.val)),
      code.scopeOccurrenceRow[triple.2.2]? = some triple.1) :
    physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
  apply (physicalRawRotationValidityProgram_eq_true_iff
    code (raw.left.map (fun row => row.ports.map Fin.val))).2
  refine ⟨?_, hscan, ?_⟩
  · simpa only [List.length_map] using hrows
  · exact rawRotationCoverage_of_completeIncidence
      code raw hsize hleft

end SymPlGH.Bridge
