module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbePairProductGraph
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryFiveProbe
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbePortTransport
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76RawCompiler
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PlanarFiniteQuery
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry

/-!
# Arity-preserving physical source cast

The Corollary 7.6 unary-leaf printer is shape-parametric:
its input is a single ternary row label. A parity source and its
exceptional source have identical numeric words and incidence data.
This module certifies the same physical word under the printer's
input type, without changing its source partition value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Every one-table ternary language has the same fixed indexed arity
family, independently of its field values. -/
theorem caiFuCor710_oneTable_arityFamily
    (P : Presentation 2)
    (first second : (Fin 3 → Fin 2) → P.K) :
    (caiFuOneTableLanguage first).toIndexedArityFamily =
      (caiFuOneTableLanguage second).toIndexedArityFamily := rfl

/-- The exact encoded planar incidence word can be re-certified as an
input to the leaf printer. Its numeric CSP and explicit
rotation are unchanged. -/
noncomputable def caiFuCor710AsExceptionalSource
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuOneTableLanguage source)) :
    FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)) := by
  let language := caiFuOneTableLanguage source
  let numeric := input.val.1
  let raw := input.val.2
  have hwell : numeric.WellFormed
      (caiFuCor76ExceptionalLanguage (K := P.K)).toIndexedArityFamily := by
    rw [caiFuCor76ExceptionalLanguage,
      ← caiFuCor710_oneTable_arityFamily P source
        (caiFuFourProbeExceptional (K := P.K))]
    exact input.property.wellFormed
  have hinc := input.incidence_counts P language
  have hzeroLeft : ∀ row ∈ raw.left, row.label = 0 := by
    change ∀ row ∈ input.val.2.left, row.label = 0
    rw [input.code_eq_embedding P language]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hzeroRight : ∀ row ∈ raw.right, row.label = 0 := by
    change ∀ row ∈ input.val.2.right, row.label = 0
    rw [input.code_eq_embedding P language]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hmajor : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    have hh := input.source_right_port_word P language
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using hh
  have harities : raw.right.map (fun row => row.ports.length) =
      numeric.constraints.map (fun item => item.scope.length) :=
    input.rightPortCounts_eq_scopeLengths P language
  have haccepted : physicalRawRotationValidityProgram.run
      (numeric, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
    have h := input.property.rotationAccepted
    rw [rawIncidenceCSPPhysicalWordProgram_run] at h
    exact h
  exact ⟨input.val,
    rawPlanarIncidenceValid_of_rightMajor P
      (caiFuCor76ExceptionalLanguage (K := P.K))
      numeric hwell raw hinc.1 hinc.2
      hzeroLeft hzeroRight hmajor harities haccepted
      (input.code_is_plane P language)⟩

/-- Viewing a source as an exceptional source keeps the underlying instance. -/
@[simp] theorem caiFuCor710AsExceptionalSource_val
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuOneTableLanguage source)) :
    (caiFuCor710AsExceptionalSource P source input).val = input.val := rfl

end SymPlGH.Bridge
