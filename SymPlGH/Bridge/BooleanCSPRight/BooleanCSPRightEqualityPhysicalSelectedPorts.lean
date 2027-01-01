module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawSelectedEdges
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint

/-!
# Physical endpoints of a selected right equality occurrence

The selected numeric scope names the actual source variable rows at
the two right-major edge IDs.  This uses the complete incidence
certificate, not a choice of equal-looking signature label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Public right-major split formula for an arbitrary list of row
arities. -/
theorem rightEquality_splitLengths_range_rowMajor
    (lengths : List ℕ) :
    lengths.splitLengths (List.range lengths.sum) =
      lengths.mapIdx (fun index count =>
        List.range' (lengths.take index).sum count) := by
  have hstep (start : ℕ) :
      lengths.splitLengths (List.range' start lengths.sum) =
        lengths.mapIdx (fun index count =>
          List.range' (start + (lengths.take index).sum) count) := by
    induction lengths generalizing start with
    | nil => simp
    | cons count counts ih =>
        simp only [List.sum_cons, List.splitLengths_cons]
        rw [List.take_range'_of_length_ge
          (by omega : count ≤ count + counts.sum)]
        rw [List.drop_range']
        simp only [Nat.mul_one, Nat.add_comm start count,
          Nat.add_sub_cancel_left]
        simp [List.mapIdx_cons, ih, List.take_succ_cons,
          add_assoc, add_left_comm]
  simpa [List.range_eq_range'] using hstep 0

/-- Every numbered edge is on the left row read from its unique
ordered CSP scope entry.  This includes loops and isolated other
variables. -/
theorem FixedLanguageRawPlanarIncidenceSource.leftEdge_of_scopeEntry
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (edge : Fin input.val.2.edgeCount)
    (vertex : Fin input.val.1.variableCount)
    (hscope : input.val.1.scopeOccurrenceRow[edge.val]? =
      some vertex.val) :
    edge ∈ (input.val.2.left.get
      ⟨vertex.val, by rw [(input.rowCounts P language).1]; exact vertex.isLt⟩).ports := by
  have hcount := (input.incidence_counts P language).1 edge
  have hmem : edge ∈ sidePorts input.val.2.left := by
    apply List.one_le_count_iff.mp
    omega
  obtain ⟨row, hrow, hedge⟩ := List.mem_flatMap.mp hmem
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hrow
  have hedge' : edge ∈ (input.val.2.left.get index).ports := by
    simpa only [← hindex] using hedge
  have hread := input.source_left_edge_scope P language index edge hedge'
  have hindexVal : index.val = vertex.val :=
    Option.some.inj (hread.symm.trans hscope)
  have hindexEq : index =
      (⟨vertex.val, by
        rw [(input.rowCounts P language).1]
        exact vertex.isLt⟩ : Fin input.val.2.left.length) :=
    Fin.ext hindexVal
  simpa only [← hindexEq] using hedge'

/-- The selected physical right row is literally the two consecutive
right-major edge IDs, in the same port order as its numeric scope. -/
theorem FixedLanguageRawPlanarIncidenceSource.selected_equality_right_ports
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    ((input.val.2.right.get
      ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩).ports.map Fin.val) =
        [input.val.1.scopePrefixCount selected,
          input.val.1.scopePrefixCount selected + 1] := by
  let lengths := input.val.1.constraints.map
    (fun item => item.scope.length)
  have hright := input.rightRows_scopeIDs P language
  have hlen : selected.val < lengths.length := by
    simp [lengths]
  have hselected : lengths[selected.val]'hlen = 2 := by
    simpa [lengths, List.get_eq_getElem] using
      congrArg List.length hscope
  have hprefix : (lengths.take selected.val).sum =
      input.val.1.scopePrefixCount selected := by
    simp [lengths, RawInstance.scopePrefixCount,
      List.map_take, List.length_flatMap]
  have hrow :
      ((input.val.2.right.map (fun row => row.ports.map Fin.val))[
          selected.val]?) =
        some [input.val.1.scopePrefixCount selected,
          input.val.1.scopePrefixCount selected + 1] := by
    rw [hright]
    change (lengths.splitLengths
      (List.range input.val.1.scopeEntryCount))[selected.val]? = _
    have hcount : input.val.1.scopeEntryCount = lengths.sum := rfl
    rw [hcount, rightEquality_splitLengths_range_rowMajor]
    have hmap : selected.val <
        (lengths.mapIdx fun index count =>
          List.range' (lengths.take index).sum count).length := by
      simpa using hlen
    rw [List.getElem?_eq_getElem hmap, List.getElem_mapIdx]
    rw [hselected, hprefix]
    simp [List.range'_eq_map_range, List.range_succ]
  have hrawIndex : selected.val < input.val.2.right.length := by
    rw [(input.rowCounts P language).2]
    exact selected.isLt
  have hmap : selected.val <
      (input.val.2.right.map (fun row => row.ports.map Fin.val)).length := by
    simpa using hrawIndex
  rw [List.getElem?_eq_getElem hmap,
    List.getElem_map] at hrow
  exact Option.some.inj hrow

/-- The first selected physical edge is on the first named variable
row of a literal EQ₂ constraint. -/
theorem FixedLanguageRawPlanarIncidenceSource.selected_equality_first_left_edge
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    let p := input.val.1.scopePrefixCount selected
    ∃ edge : Fin input.val.2.edgeCount,
      edge.val = p ∧
      edge ∈ (input.val.2.left.get
        ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩).ports := by
  dsimp
  have hword := input.val.1.scopeOccurrenceRow_selectedFirst
    selected first.val second.val hscope
  have hp : input.val.1.scopePrefixCount selected <
      input.val.1.scopeOccurrenceRow.length :=
    (List.getElem?_eq_some_iff.mp hword).1
  let edge : Fin input.val.2.edgeCount :=
    ⟨input.val.1.scopePrefixCount selected,
      by rw [← input.scopeEntryCount_eq_edgeCount P language];
         simpa [RawInstance.scopeEntryCount,
           RawInstance.scopeOccurrenceRow] using hp⟩
  exact ⟨edge, rfl,
    input.leftEdge_of_scopeEntry P language edge first hword⟩

/-- The second selected physical edge is on the second named variable
row, even if that variable is the first one. -/
theorem FixedLanguageRawPlanarIncidenceSource.selected_equality_second_left_edge
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    let p := input.val.1.scopePrefixCount selected
    ∃ edge : Fin input.val.2.edgeCount,
      edge.val = p + 1 ∧
      edge ∈ (input.val.2.left.get
        ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩).ports := by
  dsimp
  have hword := input.val.1.scopeOccurrenceRow_selectedSecond
    selected first.val second.val hscope
  have hp : input.val.1.scopePrefixCount selected + 1 <
      input.val.1.scopeOccurrenceRow.length :=
    (List.getElem?_eq_some_iff.mp hword).1
  let edge : Fin input.val.2.edgeCount :=
    ⟨input.val.1.scopePrefixCount selected + 1,
      by rw [← input.scopeEntryCount_eq_edgeCount P language];
         simpa [RawInstance.scopeEntryCount,
           RawInstance.scopeOccurrenceRow] using hp⟩
  exact ⟨edge, rfl,
    input.leftEdge_of_scopeEntry P language edge second hword⟩

end SymPlGH.Bridge
