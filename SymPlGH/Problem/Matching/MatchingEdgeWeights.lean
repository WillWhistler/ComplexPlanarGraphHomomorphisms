module

public import SymPlGH.Problem.Matching.MatchingSelection

/-!
# Explicit edge weights in the matching Holant sum

The edge-row signature is weighted equality. On a constant assignment to
its two flags it contributes its named weight if selected and one otherwise.
The final theorem removes all signature-table evaluations from the
edge-selection partition.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open scoped Classical

noncomputable section

private theorem rowValue_cons_succ {K : Type} [CommSemiring K] {e : ℕ}
    (head : Statement.Signature K 2)
    (tail : List (Statement.Signature K 2))
    (assignment : Fin e → Fin 2) (label : ℕ) (ports : List (Fin e)) :
    rowValue (head :: tail) assignment ⟨label + 1, ports⟩ =
      rowValue tail assignment ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- A valid edge row with one colour at all its ports has exactly its
expected selected or unselected weight. -/
theorem rowValue_weightedEdge_constant {K : Type} [CommSemiring K]
    {e : ℕ} (weights : List K) (assignment : Fin e → Fin 2)
    (row : Row e) (hvalid : row.Valid (weights.map weightedEdgeSignature))
    (colour : Fin 2)
    (hconstant : ∀ port : Fin row.ports.length,
      rowColours assignment row port = colour) :
    rowValue (weights.map weightedEdgeSignature) assignment row =
      if colour = 1 then weights.getD row.label 0 else 1 := by
  induction weights generalizing row with
  | nil => simp [Row.Valid] at hvalid
  | cons weight rest ih =>
      rcases row with ⟨label, ports⟩
      cases label with
      | zero =>
          have htwo : ports.length = 2 := by
            simpa [Row.Valid, List.get_eq_getElem,
              List.getElem_cons_zero, weightedEdgeSignature] using hvalid.2
          have hcolours :
              (fun i : Fin 2 => assignment
                (ports.get ⟨i.val, by rw [htwo]; exact i.isLt⟩)) =
                  fun _ => colour := by
            funext i
            exact hconstant ⟨i.val, by rw [htwo]; exact i.isLt⟩
          simp [rowValue, htwo, weightedEdgeSignature,
            List.get_eq_getElem, List.getElem_cons_zero]
          change (weightedEdgeSignature weight).table
            (fun i : Fin 2 => assignment
              (ports.get ⟨i.val, by rw [htwo]; exact i.isLt⟩)) =
                (if colour = 1 then weight else 1)
          rw [hcolours]
          simp [weightedEdgeSignature, IsUniform]
      | succ label =>
          have htail : (⟨label, ports⟩ : Row e).Valid
              (rest.map weightedEdgeSignature) := by
            rcases hvalid with ⟨hl, ha⟩
            refine ⟨by simpa using hl, ?_⟩
            simpa [List.get_eq_getElem, List.getElem_cons_succ] using ha
          rw [List.map_cons, rowValue_cons_succ,
            List.getD_cons_succ]
          exact ih ⟨label, ports⟩ htail hconstant

private theorem listProdMapGet {K : Type} [CommSemiring K]
    {e : ℕ} (rows : List (Row e)) (value : Row e → K) :
    (rows.map value).prod =
      ∏ row : Fin rows.length, value (rows.get row) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      have h := congrArg (fun weight : K => value row * weight) ih
      simp [Fin.prod_univ_succ, List.get_eq_getElem] at h ⊢

/-- A well-formed matching Holant value is exactly the weighted sum over
edge-row selections that choose one incident edge at each left vertex. -/
theorem holant_palette_eq_weighted_edgeSelections
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    holant (palette degrees weights) code =
      ∑ selection : Fin code.right.length → Fin 2,
        if LeftOneHot code
          (selectionAssignment degrees weights code hcode selection) then
          ∏ row : Fin code.right.length,
            if selection row = 1 then
              weights.getD (code.right.get row).label 0 else 1
        else 0 := by
  classical
  rw [holant_palette_eq_edgeSelections degrees weights code hcode]
  apply Finset.sum_congr rfl
  intro selection _
  let assignment := selectionAssignment degrees weights code hcode selection
  have hproduct :
      (code.right.map
        (rowValue (palette degrees weights).right assignment)).prod =
        ∏ row : Fin code.right.length,
          if selection row = 1 then
            weights.getD (code.right.get row).label 0 else 1 := by
    rw [listProdMapGet]
    apply Finset.prod_congr rfl
    intro row _
    apply rowValue_weightedEdge_constant weights assignment
      (code.right.get row) (hcode.2.1 _ (List.get_mem code.right row))
      (selection row)
    intro port
    exact selectionAssignment_at_rightPort degrees weights code
      hcode selection row port
  change (if LeftOneHot code assignment then
      (code.right.map
        (rowValue (palette degrees weights).right assignment)).prod
    else 0) =
      if LeftOneHot code assignment then
        ∏ row : Fin code.right.length,
          if selection row = 1 then
            weights.getD (code.right.get row).label 0 else 1
      else 0
  rw [hproduct]

end
end SymPlGH.Problem.Matching
