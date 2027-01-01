module

public import SymPlGH.Core.UnitIncidenceColouring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Copy tensors on complete left incidence

Each edge appears in exactly one left port. A copy factor at each
left row is a sum over its possible vertex colour. Exchanging those
finite sums with the edge sum leaves one edge assignment for each
vertex colouring, including colours of zero-port rows.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH.Statement
open SymPlGH.Bridge
open scoped Classical BigOperators

variable {α K : Type*} [Fintype α] [CommSemiring K]
    {e : ℕ}

/-- One left row permits exactly the constant colourings of its
ordered ports, counted once for each possible vertex colour. -/
noncomputable def unitIncidenceCopyWeight
    (assignment : Fin e → α) (row : Row e) : K :=
  ∑ colour : α,
    if ∀ port : Fin row.ports.length,
        assignment (row.ports.get port) = colour
    then 1 else 0

omit [Fintype α] in
private theorem unit_incidence_copy_indicators
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e,
      (sidePorts rows).count edge = 1)
    (assignment : Fin e → α)
    (vertexColour : Fin rows.length → α) :
    (∏ row : Fin rows.length,
      if ∀ port : Fin (rows.get row).ports.length,
          assignment ((rows.get row).ports.get port) =
            vertexColour row
      then (1 : K) else 0) =
    if assignment = edgeColourOfVertices rows hcount vertexColour
      then 1 else 0 := by
  classical
  have hiff :
      (∀ row : Fin rows.length,
        ∀ port : Fin (rows.get row).ports.length,
          assignment ((rows.get row).ports.get port) =
            vertexColour row) ↔
      assignment = edgeColourOfVertices rows hcount vertexColour := by
    constructor
    · intro h
      funext edge
      let position := (sidePortEquiv rows hcount).symm edge
      have hedge : edgeAt rows position = edge := by
        change (sidePortEquiv rows hcount) position = edge
        exact Equiv.apply_symm_apply (sidePortEquiv rows hcount) edge
      calc
        assignment edge = assignment (edgeAt rows position) := by
          rw [hedge]
        _ = vertexColour position.1 := h position.1 position.2
        _ = edgeColourOfVertices rows hcount vertexColour edge := rfl
    · intro h row port
      rw [h, edgeColourOfVertices_at_port]
  by_cases hall : ∀ row : Fin rows.length,
      ∀ port : Fin (rows.get row).ports.length,
        assignment ((rows.get row).ports.get port) =
          vertexColour row
  · rw [ite_eq_left (hiff.mp hall)]
    apply Finset.prod_eq_one
    intro row _
    rw [ite_eq_left (hall row)]
  · rw [ite_eq_right (fun h => hall (hiff.mpr h))]
    push Not at hall
    obtain ⟨row, port, hbad⟩ := hall
    apply Finset.prod_eq_zero (Finset.mem_univ row)
    rw [ite_eq_right]
    intro hrow
    exact hbad (hrow port)

/-- Summing a complete-left-incidence network with direct copy rows
equals summing the remaining network weights over one colour per
left row. Empty rows contribute their full colour choice. -/
theorem sum_unitIncidenceCopyWeight
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e,
      (sidePorts rows).count edge = 1)
    (rightWeight : (Fin e → α) → K) :
    (∑ assignment : Fin e → α,
      (rows.map (unitIncidenceCopyWeight assignment)).prod *
        rightWeight assignment) =
    ∑ vertexColour : Fin rows.length → α,
      rightWeight
        (edgeColourOfVertices rows hcount vertexColour) := by
  classical
  calc
    _ = ∑ assignment : Fin e → α,
        (∑ vertexColour : Fin rows.length → α,
          (∏ row : Fin rows.length,
            if ∀ port : Fin (rows.get row).ports.length,
                assignment ((rows.get row).ports.get port) =
                  vertexColour row
            then (1 : K) else 0)) *
          rightWeight assignment := by
      apply Finset.sum_congr rfl
      intro assignment _
      rw [← Fin.prod_univ_fun_getElem]
      simp only [unitIncidenceCopyWeight, List.get_eq_getElem]
      rw [Fintype.prod_sum]
    _ = ∑ vertexColour : Fin rows.length → α,
        ∑ assignment : Fin e → α,
          (∏ row : Fin rows.length,
            if ∀ port : Fin (rows.get row).ports.length,
                assignment ((rows.get row).ports.get port) =
                  vertexColour row
            then (1 : K) else 0) *
          rightWeight assignment := by
      simp only [List.get_eq_getElem]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro vertexColour _
      simp_rw [unit_incidence_copy_indicators rows hcount]
      rw [Finset.sum_eq_single
        (edgeColourOfVertices rows hcount vertexColour)]
      · simp
      · intro assignment _ hne
        simp [hne]
      · intro hnot
        exact False.elim
          (hnot (Finset.mem_univ _))

end SymPlGH
