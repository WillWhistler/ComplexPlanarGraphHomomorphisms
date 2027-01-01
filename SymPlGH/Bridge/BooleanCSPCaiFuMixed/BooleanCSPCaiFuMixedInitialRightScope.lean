module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetSourceForeignPort
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialLeftScope
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourcePortAlignment

/-!
# Original mixed right-row scope positions

The bounded-copy physical host changes row labels but retains the
ordered source CSP right-port words. This identifies an original
physical edge with its literal source constraint and scope slot.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem mapIdx_rowPorts
    {edgeCount : ℕ} (rows : List (Row edgeCount))
    (label : ℕ → Row edgeCount → ℕ) :
    (rows.mapIdx fun index row =>
      row.mapLabel (fun _ => label index row)).map Row.ports =
      rows.map Row.ports := by
  induction rows generalizing label with
  | nil => rfl
  | cons row rows ih =>
      simpa [List.mapIdx_cons, Row.mapLabel] using
        congrArg (row.ports :: ·)
          (ih (fun index row => label (index + 1) row))

/-- All physical right-row port words remain the source's indexed
right-port words after the bounded-copy and exceptional relabelings. -/
theorem caiFuMixedForwardCopyShared_rightPorts
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.right.map Row.ports =
      input.val.2.right.map Row.ports := by
  change (caiFuLeftArityRelabel
    (caiFuForwardIncidenceCode
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input))).right.map
        Row.ports = input.val.2.right.map Row.ports
  simpa [caiFuLeftArityRelabel, caiFuForwardIncidenceCode,
    caiFuIndexedRightRelabel, RawCode.mapRowLabels,
    caiFuMixedExtendedSourceCastProgram_run_val,
    List.map_map, Function.comp_def, Row.mapLabel] using
      (mapIdx_rowPorts input.val.2.right
        (fun index _ => caiFuForwardRightLabel input.val.1 index))

/-- Rowwise and portwise scope alignment survives the mixed physical
forward-copy relabeling. In particular, repeated variables retain
their separate ordered occurrence edges. -/
theorem caiFuMixedForwardCopyShared_sourcePortScopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    List.Forall₂
      (List.Forall₂ (fun value edge =>
        input.val.1.scopeOccurrenceRow[edge]? = some value))
      (input.val.1.constraints.map RawConstraint.scope)
      ((caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound).val.right.map
          (fun row => row.ports.map Fin.val)) := by
  have hports := congrArg (List.map (List.map Fin.val))
    (caiFuMixedForwardCopyShared_rightPorts P table input gadgetBound)
  have hright :
      (caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound).val.right.map
          (fun row => row.ports.map Fin.val) =
      input.val.2.right.map (fun row => row.ports.map Fin.val) := by
    calc
      _ = ((caiFuMixedForwardCopySharedPlaneInput P table input
            gadgetBound).val.right.map Row.ports).map
              (List.map Fin.val) := by
          simp only [List.map_map, Function.comp_def]
      _ = (input.val.2.right.map Row.ports).map
            (List.map Fin.val) := hports
      _ = _ := by
          simp only [List.map_map, Function.comp_def]
  rw [hright]
  exact input.source_port_scope_alignment P
    (caiFuCor76MixedLanguage P table)

/-- At one literal physical right row and port, the edge ID reads the
source constraint's scope variable at the same indexed position. -/
theorem caiFuMixedForwardCopyShared_sourceScopeAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound row port : ℕ)
    (hrow : row < (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.right.length)
    (hport : port < (((caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.right)[row]'hrow).ports.length) :
    ∃ hsource : row < input.val.1.constraints.length,
      ∃ hscope : port <
          ((input.val.1.constraints)[row]'hsource).scope.length,
        input.val.1.scopeOccurrenceRow[
          ((((caiFuMixedForwardCopySharedPlaneInput P table input
            gadgetBound).val.right)[row]'hrow).ports[port]'hport).val]? =
          some (((input.val.1.constraints)[row]'hsource).scope[port]'hscope) := by
  have hrel := caiFuMixedForwardCopyShared_sourcePortScopeAlignment
    P table input gadgetBound
  have hsource : row < input.val.1.constraints.length := by
    rw [← List.length_map (f := RawConstraint.scope)]
    rw [hrel.length_eq]
    simpa using hrow
  have hright : row <
      ((caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound).val.right.map
          (fun row => row.ports.map Fin.val)).length := by
    simpa using hrow
  have hrowRel := hrel.get (by simpa using hsource) hright
  have hscope : port <
      ((input.val.1.constraints)[row]'hsource).scope.length := by
    have hlen := hrowRel.length_eq
    simp only [List.get_eq_getElem, List.getElem_map,
      List.length_map] at hlen
    omega
  refine ⟨hsource, hscope, ?_⟩
  have hportRel := hrowRel.get
    (by simpa [List.getElem_map] using hscope)
    (by simpa [List.getElem_map] using hport)
  simpa [List.getElem_map, List.get_eq_getElem] using hportRel

/-- Typed source occurrence and scope-port witnesses for one original
mixed physical right port. -/
theorem caiFuMixedForwardCopyShared_sourceScopeAtFin
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (row : Fin (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.right.length)
    (port : Fin ((caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.right.get row).ports.length) :
    ∃ occurrence : Fin input.val.1.constraints.length,
      occurrence.val = row.val ∧
      ∃ scopePort : Fin (input.val.1.constraints.get occurrence).scope.length,
        scopePort.val = port.val ∧
        input.val.1.scopeOccurrenceRow[
          (((caiFuMixedForwardCopySharedPlaneInput P table input
            gadgetBound).val.right.get row).ports.get port).val]? =
          some ((input.val.1.constraints.get occurrence).scope.get
            scopePort) := by
  obtain ⟨hsource, hscope, hvalue⟩ :=
    caiFuMixedForwardCopyShared_sourceScopeAt P table input
      gadgetBound row.val port.val row.isLt port.isLt
  exact ⟨⟨row.val, hsource⟩, rfl, ⟨port.val, hscope⟩, rfl, hvalue⟩

end SymPlGH.Bridge
