module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram

/-!
# Typed original-port schedule for every matching right occurrence

The paid scanner's numeric row and port indices are tied to a list of
certified original adjacent pairs. Each selected edge is checked
against the original row's port count; the fixed target label may
occur repeatedly and every occurrence remains distinct by row index.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- One original adjacent sector has the literal numeric entry used
by the paid scanner. -/
theorem caiFuOriginalAdjacentRightPath_one_numeric
    (base : RawCode) (row : Fin base.right.length) (edge : ℕ)
    (hbound : edge + 1 < (base.right.get row).ports.length) :
    caiFuOriginalAdjacentNumericEntries base
      (caiFuOriginalAdjacentRightPath base row edge 1 hbound) =
      [(row.val, (edge, edge + 1))] := by
  rfl

/-- The literal all-occurrence plan, with exact original row indices
and one certified adjacent pair for every selected edge. -/
def caiFuOrderedNamedPairSchedule
    (base : RawCode) (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length) :
    List (CaiFuOriginalAdjacentRightPair base) :=
  (List.ofFn fun row : Fin base.right.length =>
    if hlabel : (base.right.get row).label = targetLabel then
      (selectedEdges.attach.flatMap fun edge =>
        caiFuOriginalAdjacentRightPath base row edge.val 1
          (hbound row hlabel edge.val edge.property))
    else []).flatten

/-- The standard-TM2 scanner prints precisely the numeric entries of
the typed all-occurrence plan. The original right row index is never
recomputed after a physical chord insertion. -/
theorem caiFuOrderedNamedPairSchedule_numeric
    (base : RawCode) (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length) :
    (caiFuOrderedAllOccurrenceCodeEntriesProgram
      targetLabel selectedEdges).run base.toNumeric =
      caiFuOriginalAdjacentNumericEntries base
        (caiFuOrderedNamedPairSchedule base targetLabel selectedEdges
          hbound) := by
  simp [caiFuOrderedNamedPairSchedule,
    caiFuOriginalAdjacentNumericEntries,
    RawCode.toNumeric, Row.toNumeric,
    List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]
  congr 1
  apply List.ofFn_inj.mpr
  funext row
  by_cases hlabel : base.right[row.val].label = targetLabel
  · simp only [dite_eq_left hlabel, List.map_flatMap]
    have hsingle (edge : {value : ℕ // value ∈ selectedEdges}) :
        List.map (caiFuOriginalAdjacentNumericEntry base)
          (caiFuOriginalAdjacentRightPath base row edge.val 1
            (hbound row hlabel edge.val edge.property)) =
          [(row.val, (edge.val, edge.val + 1))] :=
      caiFuOriginalAdjacentRightPath_one_numeric base row edge.val _
    simp_rw [hsingle]
    simp only [ite_eq_left hlabel]
    let f : ℕ → ℕ × (ℕ × ℕ) :=
      fun edge => (row.val, (edge, edge + 1))
    change selectedEdges.map f =
      selectedEdges.attach.flatMap (fun edge => [f edge.val])
    calc
      selectedEdges.map f =
          (selectedEdges.attach.map Subtype.val).map f := by
        rw [List.attach_map_subtype_val]
      _ = selectedEdges.attach.map (fun edge => f edge.val) := by
        rw [List.map_map]
        rfl
      _ = selectedEdges.attach.flatMap (fun edge => [f edge.val]) :=
        List.map_eq_flatMap
  · simp [hlabel]

end SymPlGH.Bridge
