module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedNandHardSeed
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyNumericDegreeProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationChecker

/-!
# Source-paid occurrence rows for the signed-NAND planar CSP

The mixed source stores each edge and unary occurrence separately. Its
numeric CSP image numbers the two ports of every edge first, then the
single port of every unary. This module prints, for every declared
variable, the exact list of those physical occurrence IDs. The output
has one framed row even for an isolated variable. A repeated endpoint
or repeated edge contributes distinct IDs, so no incidence is collapsed.

This printer does not choose a planar cyclic order. The flat order below
is a complete incidence table, and a later rotation printer may reorder
each row while preserving these occurrence IDs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity.MixedCode

abbrev N_booleanCSPSignedNandIncidenceRows := natBitEncoding
abbrev BooleanCSPSignedNandIncidenceRows.LN := listBitEncoding N_booleanCSPSignedNandIncidenceRows
open BooleanCSPSignedNandIncidenceRows
abbrev BooleanCSPSignedNandIncidenceRows.Pair := prodBitEncoding N_booleanCSPSignedNandIncidenceRows N_booleanCSPSignedNandIncidenceRows
abbrev BooleanCSPSignedNandIncidenceRows.Source := prodBitEncoding N_booleanCSPSignedNandIncidenceRows LN

/-- The flattened scope entry at index `id` is paired with its source
position, without trusting any binary count to fund the output. -/
noncomputable def caiFuSignedNandIndexedScopesProgram :
    Program RawInstance (List (ℕ × ℕ))
      RawInstance.complexityBitEncoding (listBitEncoding Pair) :=
  (enumerateFramedList N_booleanCSPSignedNandIncidenceRows).comp RawInstance.scopeOccurrenceRowProgram

/-- The indexed scopes program pairs each entry of the scope occurrence row with its position. -/
@[simp] theorem caiFuSignedNandIndexedScopesProgram_run
    (code : RawInstance) :
    caiFuSignedNandIndexedScopesProgram.run code =
      code.scopeOccurrenceRow.mapIdx (fun id value =>
        (id, value)) := by
  simp [caiFuSignedNandIndexedScopesProgram]

/-- Filter the source-paid indexed entries to one physical variable
and retain only their occurrence IDs. The index is the CSP port ID,
not an edge identifier from the original mixed graph. -/
noncomputable def caiFuSignedNandVariableOccurrenceIdsProgram :
    Program (ℕ × List ℕ) (List ℕ) Source LN := by
  let indexed : Program (ℕ × List ℕ) (List (ℕ × ℕ))
      Source (listBitEncoding Pair) :=
    (enumerateFramedList N_booleanCSPSignedNandIncidenceRows).comp (projectSecond N_booleanCSPSignedNandIncidenceRows LN)
  let sameVariable : Program ((ℕ × List ℕ) × (ℕ × ℕ)) Bool
      (prodBitEncoding Source Pair) boolBitEncoding := by
    let requested := (projectFirst N_booleanCSPSignedNandIncidenceRows LN).comp
      (projectFirst Source Pair)
    let present := (projectSecond N_booleanCSPSignedNandIncidenceRows N_booleanCSPSignedNandIncidenceRows).comp
      (projectSecond Source Pair)
    exact equal.comp (requested.fanout present)
  let selected := retainedFramedFilter Source Pair indexed sameVariable
  exact (mapFramedList (projectFirst N_booleanCSPSignedNandIncidenceRows N_booleanCSPSignedNandIncidenceRows)).comp selected

/-- The occurrence identifiers program lists the occurrences of a vertex. -/
@[simp] theorem caiFuSignedNandVariableOccurrenceIdsProgram_run
    (vertexId : ℕ) (entries : List ℕ) :
    caiFuSignedNandVariableOccurrenceIdsProgram.run
      (vertexId, entries) =
        ((entries.mapIdx (fun id value => (id, value))).filter
          (fun entry => vertexId = entry.2)).map Prod.fst := by
  simp [caiFuSignedNandVariableOccurrenceIdsProgram,
    retainedFramedFilter_run]

/-- Exact incidence membership: each retained ID is an actual flattened
scope position with the requested variable at that position. In
particular, two equal variable names at different ports remain two
different IDs. -/
theorem caiFuSignedNandVariableOccurrenceIdsProgram_mem
    (vertexId : ℕ) (entries : List ℕ) (id : ℕ) :
    id ∈ caiFuSignedNandVariableOccurrenceIdsProgram.run
      (vertexId, entries) ↔
        ∃ h : id < entries.length, entries[id] = vertexId := by
  rw [caiFuSignedNandVariableOccurrenceIdsProgram_run]
  constructor
  · intro h
    obtain ⟨pair, hpair, hid⟩ := List.mem_map.mp h
    obtain ⟨hpair, hvariable⟩ := List.mem_filter.mp hpair
    obtain ⟨position, hposition, heq⟩ := List.mem_mapIdx.mp hpair
    subst pair
    simp only at hid
    subst position
    exact ⟨hposition, (of_decide_eq_true hvariable).symm⟩
  · rintro ⟨hid, hvalue⟩
    apply List.mem_map.mpr
    refine ⟨(id, entries[id]), ?_, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_mapIdx.mpr ⟨id, hid, rfl⟩, ?_⟩
    exact decide_eq_true hvalue.symm

/-- A physical port ID appears at most once in any variable row. This
remains true when one graph edge has the same endpoint at both ports:
those ports have distinct flattened IDs. -/
theorem caiFuSignedNandVariableOccurrenceIdsProgram_nodup
    (vertexId : ℕ) (entries : List ℕ) :
    (caiFuSignedNandVariableOccurrenceIdsProgram.run
      (vertexId, entries)).Nodup := by
  rw [caiFuSignedNandVariableOccurrenceIdsProgram_run]
  have hfull :
      ((entries.mapIdx (fun id value => (id, value))).map
        Prod.fst) = List.range entries.length := by
    simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map,
      List.map_map, Function.comp_def]
  apply List.Nodup.sublist
    ((List.filter_sublist (l :=
      entries.mapIdx (fun id value => (id, value)))).map
        Prod.fst)
  rw [hfull]
  exact List.nodup_range

/-- Every declared variable receives a framed occurrence row, even
when it has no constraint ports. The outer loop is paid for by the
unary variable bound in the source word. -/
noncomputable def caiFuSignedNandAllOccurrenceRowsProgram :
    Program RawInstance (List (List ℕ))
      RawInstance.complexityBitEncoding (listBitEncoding LN) :=
  (mapFramedList caiFuSignedNandVariableOccurrenceIdsProgram).comp
    rawInstanceVariableScopeRowsProgram

/-- The occurrence rows program lists the occurrences of each variable. -/
@[simp] theorem caiFuSignedNandAllOccurrenceRowsProgram_run
    (code : RawInstance) :
    caiFuSignedNandAllOccurrenceRowsProgram.run code =
      (List.range code.variableCount).map (fun vertexId =>
        ((code.scopeOccurrenceRow.mapIdx (fun id value =>
          (id, value))).filter
            (fun entry => vertexId = entry.2)).map Prod.fst) := by
  simp [caiFuSignedNandAllOccurrenceRowsProgram, List.map_map,
    Function.comp_def]

/-- There is one occurrence row per variable. -/
@[simp] theorem caiFuSignedNandAllOccurrenceRowsProgram_length
    (code : RawInstance) :
    (caiFuSignedNandAllOccurrenceRowsProgram.run code).length =
      code.variableCount := by
  rw [caiFuSignedNandAllOccurrenceRowsProgram_run]
  simp

/-- The complete physical row at a declared variable is exactly the
source-paid indexed filter, with no deduplication of repeated names. -/
theorem caiFuSignedNandAllOccurrenceRowsProgram_get
    (code : RawInstance) (vertexId : Fin code.variableCount) :
    (caiFuSignedNandAllOccurrenceRowsProgram.run code)[vertexId.val]? =
      some (caiFuSignedNandVariableOccurrenceIdsProgram.run
        (vertexId.val, code.scopeOccurrenceRow)) := by
  rw [caiFuSignedNandAllOccurrenceRowsProgram_run]
  simp [caiFuSignedNandVariableOccurrenceIdsProgram_run]

end SymPlGH.Bridge
