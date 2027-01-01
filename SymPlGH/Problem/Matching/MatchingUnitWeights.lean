module

public import SymPlGH.Problem.Matching.MatchingLoopPartition

/-!
# Matching codes remain valid when edge weights change

Matching palette validity depends on edge-label count and the constant
arity two, not on the field values at those labels. This permits a
unit-weight copy of a well-formed matching code for sign recovery.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open scoped Classical

/-- The weight list with every weight replaced by one. -/
def unitWeights {K : Type} [One K] (weights : List K) :
    List K := weights.map fun _ => 1

/-- Unitizing a weight list preserves its length. -/
@[simp] theorem unitWeights_length
    {K : Type} [One K] (weights : List K) :
    (unitWeights weights).length = weights.length := by
  simp [unitWeights]

/-- Validity of a row against the weighted edge palette depends only on the number of weights. -/
theorem rowValid_weightedEdge_of_length_eq
    {K : Type} [CommSemiring K] {e : ℕ}
    (first second : List K)
    (hlength : first.length = second.length)
    (row : Row e) :
    row.Valid (first.map weightedEdgeSignature) ↔
      row.Valid (second.map weightedEdgeSignature) := by
  constructor <;> intro h
  · obtain ⟨hlabel, harity⟩ := h
    refine ⟨by simpa [hlength] using hlabel, ?_⟩
    simpa [Row.Valid, List.get_eq_getElem,
      List.getElem_map, weightedEdgeSignature]
      using harity
  · obtain ⟨hlabel, harity⟩ := h
    refine ⟨by simpa [← hlength] using hlabel, ?_⟩
    simpa [Row.Valid, List.get_eq_getElem,
      List.getElem_map, weightedEdgeSignature]
      using harity

/-- Well-formedness of a code against the matching palette depends only on the number of edge
    weights. -/
theorem rawCodeWellFormed_palette_weights_congr
    {K : Type} [CommSemiring K]
    (degrees : List ℕ)
    (first second : List K)
    (hlength : first.length = second.length)
    (code : RawCode) :
    code.WellFormed (palette degrees first) ↔
      code.WellFormed (palette degrees second) := by
  constructor <;> intro h
  · refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
    intro row hrow
    exact (rowValid_weightedEdge_of_length_eq
      first second hlength row).mp (h.2.1 row hrow)
  · refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
    intro row hrow
    exact (rowValid_weightedEdge_of_length_eq
      first second hlength row).mpr (h.2.1 row hrow)

/-- A well-formed matching code stays well formed when all edge weights are changed to one. -/
theorem rawCodeWellFormed_unitWeights
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    code.WellFormed
      (palette degrees (unitWeights weights)) :=
  (rawCodeWellFormed_palette_weights_congr
    degrees weights (unitWeights weights)
      (unitWeights_length weights).symm code).mp hcode

end SymPlGH.Problem.Matching
