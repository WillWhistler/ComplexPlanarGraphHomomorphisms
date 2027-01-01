module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedIndex
public import PlanarHom.ColoringIncidenceTransport

/-!
# Incidence comparison for the paid selected-loop graph

The abstract added-edge type is the selected physical vertex subtype.
The paid graph stores those loops after all original edge occurrences.
This module identifies the two edge types and their ordered endpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open scoped Classical

set_option backward.isDefEq.respectTransparency false

/-- Trace-labelled physical vertices as a finite subtype. -/
def binaryMixedTraceSelectedPublic
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices) :
    Finset (Fin input.val.vertices) :=
  Finset.univ.filter (fun vertex =>
    labels.get (Fin.cast complete.symm vertex) = 1)

/-- The paid list index and the abstract selected vertex subtype are
equivalent, including selected isolated vertices. -/
def binaryMixedTraceSelectedPublicEquiv
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices) :
    Fin (binaryMixedTraceSelectedVertices labels).length ≃
      binaryMixedTraceSelectedPublic input labels complete := by
  let cast : Fin labels.length ≃ Fin input.val.vertices := finCongr complete
  let selected := binaryMixedTraceSelectedPublic input labels complete
  have predicate (vertex : Fin labels.length) :
      labels.get vertex = 1 ↔ cast vertex ∈ selected := by
    simp [cast, selected, binaryMixedTraceSelectedPublic]
  exact (binaryMixedTraceSelectedIndexEquiv labels).trans
    (Equiv.subtypeEquiv cast predicate)

/-- At a printed loop index, the two numeric endpoints are exactly the
physical vertex represented by the selected subtype. -/
theorem binaryMixedTraceSelectedPublicEquiv_symm_get
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices)
    (vertex : binaryMixedTraceSelectedPublic input labels complete) :
    (binaryMixedTraceSelectedVertices labels).get
      ((binaryMixedTraceSelectedPublicEquiv input labels complete).symm vertex) =
        vertex.1.val := by
  have same := (binaryMixedTraceSelectedPublicEquiv input labels complete).apply_symm_apply vertex
  change
    ((binaryMixedTraceSelectedPublicEquiv input labels complete)
      ((binaryMixedTraceSelectedPublicEquiv input labels complete).symm vertex)).1.val =
      vertex.1.val
  exact congrArg (fun x : binaryMixedTraceSelectedPublic input labels complete => x.1.val) same

/-- Edge names in the abstract sum type and the paid appended list. -/
def binaryMixedTraceSelectedEdgeEquiv
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices) :
    Fin input.val.edges.length ⊕ binaryMixedTraceSelectedPublic input labels complete ≃
      Fin (appendSelectedMixedTraceLoops input labels complete).val.edges.length := by
  have length : input.val.edges.length +
      (binaryMixedTraceSelectedVertices labels).length =
      (appendSelectedMixedTraceLoops input labels complete).val.edges.length := by
    simp [appendSelectedMixedTraceLoops]
  exact (Equiv.sumCongr (Equiv.refl _)
    (binaryMixedTraceSelectedPublicEquiv input labels complete).symm).trans
      (finSumFinEquiv.trans (finCongr length))

/-- Literal source/destination comparison for every old edge and
private loop; old edge IDs remain the entire prefix. -/
theorem binaryMixedTraceSelectedEdgeEquiv_read
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices)
    (edge : Fin input.val.edges.length ⊕
      binaryMixedTraceSelectedPublic input labels complete) :
    (appendSelectedMixedTraceLoops input labels complete).val.edges.get
      (binaryMixedTraceSelectedEdgeEquiv input labels complete edge) =
      ((addSelectedRegularLoops
          (input.val.toGraph (Classical.choose input.property))
          (binaryMixedTraceSelectedPublic input labels complete)).src edge |>.val,
       (addSelectedRegularLoops
          (input.val.toGraph (Classical.choose input.property))
          (binaryMixedTraceSelectedPublic input labels complete)).dst edge |>.val) := by
  rcases edge with old | new
  · let loops := (binaryMixedTraceSelectedVertices labels).map
      (fun vertex => (vertex, vertex))
    have inside : old.val < (input.val.edges ++ loops).length := by
      rw [List.length_append]
      exact lt_of_lt_of_le old.isLt (Nat.le_add_right _ _)
    change (input.val.edges ++ loops)[old.val]'inside =
      (input.val.edges[old.val].1, input.val.edges[old.val].2)
    rw [List.getElem_append_left old.isLt]
  · let loops := (binaryMixedTraceSelectedVertices labels).map
      (fun vertex => (vertex, vertex))
    let index := (binaryMixedTraceSelectedPublicEquiv input labels complete).symm new
    have within : index.val < loops.length := by
      simp [loops]
    have inside : input.val.edges.length + index.val <
        (input.val.edges ++ loops).length := by
      rw [List.length_append]
      exact Nat.add_lt_add_left within _
    change (input.val.edges ++ loops)[input.val.edges.length + index.val]'inside =
      (new.1.val, new.1.val)
    calc
      _ = loops[index.val]'within := by
        rw [List.getElem_append_right (Nat.le_add_right input.val.edges.length index.val)]
        simp only [Nat.add_sub_cancel_left]
      _ = (new.1.val, new.1.val) := by
        simp only [loops, List.getElem_map]
        have read := binaryMixedTraceSelectedPublicEquiv_symm_get
          input labels complete new
        exact congrArg (fun x : ℕ => (x, x)) read

/-- The paid public edge list and the selected-subtype abstract graph
have the same ordered endpoint incidence. -/
def binaryMixedTraceSelectedLoopIncidence
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph
        (addSelectedRegularLoops
          (input.val.toGraph (Classical.choose input.property))
          (binaryMixedTraceSelectedPublic input labels complete)))
      (toPlanarHomGraph
        ((appendSelectedMixedTraceLoops input labels complete).val.toGraph
          (Classical.choose (appendSelectedMixedTraceLoops input labels complete).property))) := {
  vertex := Equiv.refl _
  edge := binaryMixedTraceSelectedEdgeEquiv input labels complete
  src_eq edge := Fin.ext
    (congrArg Prod.fst
      (binaryMixedTraceSelectedEdgeEquiv_read input labels complete edge))
  dst_eq edge := Fin.ext
    (congrArg Prod.snd
      (binaryMixedTraceSelectedEdgeEquiv_read input labels complete edge))
}

end SymPlGH.GHStatement
