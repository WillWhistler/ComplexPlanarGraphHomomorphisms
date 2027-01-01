module

public import SymPlGH.Problem.Matching.MatchingHolant

/-!
The finite matching palette: row values of one-hot and weighted edge signatures, the local matching
laws of the palette, and its Holant value as the weighted sum over matching assignments.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open scoped Classical

private theorem rowValue_cons_succ {K : Type} [CommSemiring K] {e : ℕ}
    (head : Signature K 2) (tail : List (Signature K 2))
    (assignment : Fin e → Fin 2) (label : ℕ) (ports : List (Fin e)) :
    rowValue (head :: tail) assignment ⟨label + 1, ports⟩ =
      rowValue tail assignment ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- On a valid vertex row, the row value of the exact-one signature is one for a one-hot colouring
    and zero otherwise. -/
theorem rowValue_oneHot {K : Type} [CommSemiring K]
    {e : ℕ} (degrees : List ℕ) (assignment : Fin e → Fin 2)
    (row : Row e) (hvalid : row.Valid (degrees.map (oneHotSignature (K := K)))) :
    rowValue (degrees.map (oneHotSignature (K := K))) assignment row =
      if IsOneHot (rowColours assignment row) then 1 else 0 := by
  induction degrees generalizing row with
  | nil =>
      simp [Row.Valid] at hvalid
  | cons degree rest ih =>
      rcases row with ⟨label, ports⟩
      cases label with
      | zero =>
          have hlength : ports.length = degree := by
            simpa [Row.Valid, List.get_eq_getElem,
              List.getElem_cons_zero, oneHotSignature] using hvalid.2
          subst degree
          simp [rowValue, oneHotSignature,
            List.get_eq_getElem, List.getElem_cons_zero]
          change (if IsOneHot (fun port : Fin ports.length =>
              assignment (ports.get port)) then (1 : K) else 0) =
            (if IsOneHot (fun port : Fin ports.length =>
              assignment (ports.get port)) then (1 : K) else 0)
          rfl
      | succ label =>
          have htail : (⟨label, ports⟩ : Row e).Valid
              (rest.map (oneHotSignature (K := K))) := by
            rcases hvalid with ⟨hl, ha⟩
            refine ⟨by simpa using hl, ?_⟩
            simpa [List.get_eq_getElem, List.getElem_cons_succ] using ha
          rw [List.map_cons, rowValue_cons_succ]
          exact ih ⟨label, ports⟩ htail

/-- A weighted edge row takes value zero on a colouring that is not constant on its two ports. -/
theorem rowValue_weightedEdge_zero_of_not_uniform
    {K : Type} [CommSemiring K] {e : ℕ}
    (weights : List K) (assignment : Fin e → Fin 2)
    (row : Row e)
    (hvalid : row.Valid (weights.map weightedEdgeSignature))
    (hnot : ¬IsUniform (rowColours assignment row)) :
    rowValue (weights.map weightedEdgeSignature) assignment row = 0 := by
  induction weights generalizing row with
  | nil =>
      simp [Row.Valid] at hvalid
  | cons weight rest ih =>
      rcases row with ⟨label, ports⟩
      cases label with
      | zero =>
          have htwo : ports.length = 2 := by
            simpa [Row.Valid, List.get_eq_getElem,
              List.getElem_cons_zero, weightedEdgeSignature] using hvalid.2
          have hnot' : ¬IsUniform (fun i : Fin 2 =>
              assignment (ports.get ⟨i.val, by rw [htwo]; exact i.isLt⟩)) := by
            intro hun
            apply hnot
            intro i j
            exact hun (Fin.cast htwo i) (Fin.cast htwo j)
          simp [rowValue, htwo, weightedEdgeSignature,
            List.get_eq_getElem, List.getElem_cons_zero]
          change (if IsUniform (fun i : Fin 2 =>
              assignment (ports.get ⟨i.val, by rw [htwo]; exact i.isLt⟩))
              then (if assignment (ports.get ⟨0, by omega⟩) = 1
                then weight else 1) else 0) = 0
          exact ite_eq_right hnot'
      | succ label =>
          have htail : (⟨label, ports⟩ : Row e).Valid
              (rest.map weightedEdgeSignature) := by
            rcases hvalid with ⟨hl, ha⟩
            refine ⟨by simpa using hl, ?_⟩
            simpa [List.get_eq_getElem, List.getElem_cons_succ] using ha
          rw [List.map_cons, rowValue_cons_succ]
          exact ih ⟨label, ports⟩ htail hnot

/-- The explicit finite matching palette satisfies the local laws on
every well-formed code, including parallel edges and isolated vertices. -/
theorem palette_localMatchingLaws {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    LocalMatchingLaws (palette degrees weights) code := by
  refine ⟨?_, ?_⟩
  · intro assignment row hrow
    exact rowValue_oneHot degrees assignment row (hcode.1 row hrow)
  · intro assignment row hrow hnot
    exact rowValue_weightedEdge_zero_of_not_uniform
      weights assignment row (hcode.2.1 row hrow) hnot

/-- The finite palette's actual Holant value is the weighted sum over
matching assignments to its incidence flags. -/
theorem holant_palette_eq_matching_assignments
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    holant (palette degrees weights) code =
      ∑ assignment : Fin code.edgeCount → Fin 2,
        if IsMatchingAssignment code assignment then
          (code.right.map
            (rowValue (palette degrees weights).right assignment)).prod
        else 0 :=
  holant_eq_matching_assignments (palette degrees weights) code
    (palette_localMatchingLaws degrees weights code hcode)

end SymPlGH.Problem.Matching
