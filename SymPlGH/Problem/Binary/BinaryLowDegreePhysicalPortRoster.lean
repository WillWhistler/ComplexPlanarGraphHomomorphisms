module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalPortID

/-!
# Canonical numeric row as the exact typed incident-port roster

The paid source-end and target-end scans enumerate precisely the
typed physical ports at each vertex, without duplicates. The two
numeric ranges are disjoint even for a loop, whose ends are distinct
elements of the typed sum.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

/-- Every typed physical port occurs in the paid row of its endpoint. -/
theorem binaryMixedNumericPhysicalPorts_mem_typed
    (graph : GraphCode) (hvalid : graph.Valid)
    (port : Fin graph.edges.length ⊕ Fin graph.edges.length) :
    binaryLowDegreePhysicalPortID port ∈
      binaryMixedNumericPhysicalPorts
        (graphPortEndpoint (graph.toGraph hvalid) port).val
        graph.edges := by
  cases port with
  | inl edge =>
      apply List.mem_append_left
      rw [binaryMixedNumericSourceScope_eq_typed]
      apply List.mem_map.mpr
      refine ⟨edge, ?_, rfl⟩
      simp [binaryMixedSourceEdges, graphPortEndpoint,
        GraphCode.toGraph, List.get_eq_getElem]
  | inr edge =>
      apply List.mem_append_right
      rw [binaryMixedNumericTargetScope_eq_typed]
      apply List.mem_map.mpr
      refine ⟨edge.val, ?_, rfl⟩
      apply List.mem_map.mpr
      refine ⟨edge, ?_, rfl⟩
      simp [binaryMixedTargetEdges, graphPortEndpoint,
        GraphCode.toGraph, List.get_eq_getElem]

/-- The canonical physical row has no duplicate port ID. This is
where the two occurrences of a loop are kept separate. -/
theorem binaryMixedNumericPhysicalPorts_nodup
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    (binaryMixedNumericPhysicalPorts vertex edges).Nodup := by
  have hsource :
      (binaryMixedNumericEndScope true vertex edges).Nodup := by
    let graph : GraphCode := ⟨0, edges⟩
    have h := binaryMixedNumericSourceScope_eq_typed graph vertex
    change binaryMixedNumericEndScope true vertex edges = _ at h
    rw [h]
    exact ((List.nodup_finRange edges.length).filter _).map
      Fin.val_injective
  have htarget :
      (binaryMixedNumericEndScope false vertex edges).Nodup := by
    let graph : GraphCode := ⟨0, edges⟩
    have h := binaryMixedNumericTargetScope_eq_typed graph vertex
    change binaryMixedNumericEndScope false vertex edges = _ at h
    rw [h]
    exact ((List.nodup_finRange edges.length).filter _).map
      Fin.val_injective
  apply List.nodup_append.mpr
  refine ⟨hsource,
    htarget.map (fun _ _ h => by omega), ?_⟩
  intro x hx y hy heq
  have hxBound : x < edges.length := by
    let graph : GraphCode := ⟨0, edges⟩
    rw [binaryMixedNumericSourceScope_eq_typed graph vertex] at hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact e.isLt
  obtain ⟨e, _, he⟩ := List.mem_map.mp hy
  subst y
  omega

end SymPlGH.GHStatement
