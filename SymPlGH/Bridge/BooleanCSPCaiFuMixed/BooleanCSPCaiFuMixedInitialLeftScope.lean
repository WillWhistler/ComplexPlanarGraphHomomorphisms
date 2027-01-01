module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftCount
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint

/-!
# Source scope on the mixed physical host's original left rows

The mixed forward-copy compiler changes row labels and the copy bound,
but retains every source edge and ordered variable row. Consequently
an edge on an original physical left row belongs to that same source
CSP variable, including repeated occurrences and isolated rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The shared-bound host preserves each ordered original variable
port word exactly. -/
theorem caiFuMixedForwardCopyShared_leftPorts
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.left.map Row.ports =
      input.val.2.left.map Row.ports := by
  change (caiFuLeftArityRelabel
    (caiFuForwardIncidenceCode
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input))).left.map
        Row.ports = input.val.2.left.map Row.ports
  simp [caiFuLeftArityRelabel, caiFuForwardIncidenceCode,
    caiFuIndexedRightRelabel, RawCode.mapRowLabels,
    caiFuMixedExtendedSourceCastProgram_run_val]

/-- Physical edge names remain the source's edge names after both
right-label and left-copy-label changes. -/
theorem caiFuMixedForwardCopyShared_edgeCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.edgeCount = input.val.2.edgeCount := rfl

/-- Every edge incident to the host's original physical left row
has that row's source CSP variable index. -/
theorem caiFuMixedForwardCopyShared_leftEdgeScope
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (row : Fin (caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound).val.left.length)
    (edge : Fin (caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound).val.edgeCount)
    (hmem : edge ∈ ((caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound).val.left.get row).ports) :
    input.val.1.scopeOccurrenceRow[edge.val]? = some row.val := by
  let source := caiFuMixedForwardCopySharedPlaneInput P table input gadgetBound
  let row' : Fin input.val.2.left.length :=
    Fin.cast (by
      have h := congrArg List.length
        (caiFuMixedForwardCopyShared_leftPorts P table input gadgetBound)
      exact (List.length_map (as := source.val.left) Row.ports).symm.trans
        (h.trans (List.length_map (as := input.val.2.left) Row.ports))) row
  let edge' : Fin input.val.2.edgeCount :=
    Fin.cast (caiFuMixedForwardCopyShared_edgeCount P table input
      gadgetBound) edge
  have hmem' : edge' ∈ (input.val.2.left.get row').ports := by
    have hports := congrArg
      (fun rows : List (List (Fin input.val.2.edgeCount)) => rows[row.val]?)
      (caiFuMixedForwardCopyShared_leftPorts P table input gadgetBound)
    have hsourceBound : row.val < source.val.left.length := row.isLt
    have hinputBound : row.val < input.val.2.left.length := row'.isLt
    have hsourceMapBound : row.val <
        (source.val.left.map Row.ports).length := by simpa using hsourceBound
    have hinputMapBound : row.val <
        (input.val.2.left.map Row.ports).length := by simpa using hinputBound
    change (source.val.left.map Row.ports)[row.val]? =
      (input.val.2.left.map Row.ports)[row.val]? at hports
    rw [List.getElem?_eq_getElem hsourceMapBound,
      List.getElem?_eq_getElem hinputMapBound] at hports
    simp only [List.getElem_map] at hports
    have hrow := Option.some.inj hports
    simpa [source, row', edge'] using hrow ▸ hmem
  exact input.source_left_edge_scope P
    (caiFuCor76MixedLanguage P table) row' edge' hmem'

end SymPlGH.Bridge
