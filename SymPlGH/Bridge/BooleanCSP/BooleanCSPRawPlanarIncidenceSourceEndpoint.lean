module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRowCounts
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawRotationCoverageOfCompleteCode
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip

/-!
# Source endpoints of a checked physical CSP incidence code

The source's accepted rotation table identifies each edge on a variable
row with the variable in that occurrence's ordered CSP scope. This is
the endpoint relation preserved by component filtering and renaming.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The edge at a physical variable row belongs to that variable's
source scope occurrence. -/
theorem FixedLanguageRawPlanarIncidenceSource.source_left_edge_scope
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (i : Fin input.val.2.left.length)
    (edge : Fin input.val.2.edgeCount)
    (hmem : edge ∈ (input.val.2.left.get i).ports) :
    input.val.1.scopeOccurrenceRow[edge.val]? = some i.val := by
  let rows := input.val.2.left.map
    (fun row => row.ports.map Fin.val)
  have hi : i.val < rows.length := by
    simp [rows]
  have hmem' : edge.val ∈ rows[i.val] := by
    change edge.val ∈
      (input.val.2.left.map
        (fun row => row.ports.map Fin.val))[i.val]
    rw [List.getElem_map]
    exact List.mem_map.mpr ⟨edge, hmem, rfl⟩
  have haccepted : physicalRawRotationValidityProgram.run
      (input.val.1, rows) = true := by
    have h := input.property.rotationAccepted
    rw [rawIncidenceCSPPhysicalWordProgram_run] at h
    exact h
  exact physicalRawRotationScan_of_accepted
    input.val.1 rows haccepted i.val hi
    edge.val hmem'

/-- In the checked source code, the ordered right ports enumerate the
source CSP scope occurrences by their original row-major IDs. -/
theorem FixedLanguageRawPlanarIncidenceSource.source_right_port_word
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (input.val.2.right.map
      (fun row => row.ports.map Fin.val)).flatten =
        List.range input.val.2.edgeCount := by
  rw [input.rightRows_scopeIDs P language,
    ← input.scopeEntryCount_eq_edgeCount P language]
  apply List.flatten_splitLengths
  simp [RawInstance.scopeEntryCount]

end SymPlGH.Bridge
