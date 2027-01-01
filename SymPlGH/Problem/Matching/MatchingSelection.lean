module

public import SymPlGH.Problem.Matching.MatchingPaletteLaws
public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# Edge selections and uniform incidence assignments

A well-formed matching-palette code has exactly two incidence flags at
every right row, and each flag belongs to exactly one right row. A Boolean
edge selection therefore determines all flag colours. Conversely, every
flag assignment constant on each right row comes from one edge selection.
This handles parallel graph edges because right rows carry their own indices.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open scoped Classical

noncomputable section

/-- A Boolean flag assignment agrees across every right-side graph edge. -/
def RightUniform (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : Prop :=
  ∀ row ∈ code.right, IsUniform (rowColours assignment row)

/-- Every left vertex has one selected incidence flag. -/
def LeftOneHot (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : Prop :=
  ∀ row ∈ code.left, IsOneHot (rowColours assignment row)

/-- An assignment is a matching assignment exactly when it is one-hot on left rows and uniform on
    right rows. -/
theorem isMatchingAssignment_iff (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    IsMatchingAssignment code assignment ↔
      LeftOneHot code assignment ∧ RightUniform code assignment :=
  Iff.rfl

/-- Every right row of a well-formed matching code has arity two. -/
theorem rightRow_arity_two {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    (code.right.get row).ports.length = 2 := by
  obtain ⟨_, hlength⟩ := hcode.2.1
    (code.right.get row) (List.get_mem code.right row)
  simpa [palette, List.get_eq_getElem, List.getElem_map,
    weightedEdgeSignature] using hlength

/-- Assign each incidence flag the colour selected for its unique right
row. The right-side unit-incidence equation identifies that row. -/
def selectionAssignment {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2) :
    Fin code.edgeCount → Fin 2 :=
  fun edge => selection
    ((sidePortEquiv code.right hcode.2.2.2).symm edge).1

/-- The selection assignment takes the value `selection row` on every edge at a port of right row
    `row`. -/
theorem selectionAssignment_at_rightPort
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (row : Fin code.right.length)
    (port : Fin (code.right.get row).ports.length) :
    selectionAssignment degrees weights code hcode selection
      ((code.right.get row).ports.get port) = selection row := by
  change selection
    ((sidePortEquiv code.right hcode.2.2.2).symm
      ((sidePortEquiv code.right hcode.2.2.2) ⟨row, port⟩)).1 =
        selection row
  rw [Equiv.symm_apply_apply]

/-- The assignment induced by an edge selection is uniform on every right row. -/
theorem selectionAssignment_rightUniform
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2) :
    RightUniform code
      (selectionAssignment degrees weights code hcode selection) := by
  intro row hrow
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hrow
  intro i j
  rw [rowColours, rowColours,
    selectionAssignment_at_rightPort degrees weights code hcode selection index i,
    selectionAssignment_at_rightPort degrees weights code hcode selection index j]

/-- Recover an edge's selected colour at the first of its two flags. -/
def selectionOfUniformAssignment {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (assignment : Fin code.edgeCount → Fin 2)
    (row : Fin code.right.length) : Fin 2 :=
  assignment ((code.right.get row).ports.get
    ⟨0, by rw [rightRow_arity_two degrees weights code hcode row]; decide⟩)

/-- Reading back the selection of the assignment induced by a selection recovers the selection. -/
theorem selectionOf_selectionAssignment
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2) :
    selectionOfUniformAssignment degrees weights code hcode
      (selectionAssignment degrees weights code hcode selection) =
        selection := by
  funext row
  exact selectionAssignment_at_rightPort degrees weights code hcode
    selection row ⟨0, by rw [rightRow_arity_two degrees weights code hcode row]; decide⟩

/-- A right-uniform assignment is the assignment induced by its own edge selection. -/
theorem selectionAssignment_of_uniform
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (assignment : Fin code.edgeCount → Fin 2)
    (huniform : RightUniform code assignment) :
    selectionAssignment degrees weights code hcode
      (selectionOfUniformAssignment degrees weights code hcode assignment) =
        assignment := by
  funext edge
  let position := (sidePortEquiv code.right hcode.2.2.2).symm edge
  let row := position.1
  have hrow : (code.right.get row) ∈ code.right :=
    List.get_mem code.right row
  have hsame := huniform (code.right.get row) hrow
    ⟨0, by rw [rightRow_arity_two degrees weights code hcode row]; decide⟩
    position.2
  have hedge : (code.right.get row).ports.get position.2 = edge := by
    exact (sidePortEquiv code.right hcode.2.2.2).apply_symm_apply edge
  change assignment ((code.right.get row).ports.get
    ⟨0, by rw [rightRow_arity_two degrees weights code hcode row]; decide⟩) =
      assignment edge
  rw [← hedge]
  exact hsame

/-- Uniform flag assignments and edge-row selections are equivalent. -/
def selectionEquiv {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (Fin code.right.length → Fin 2) ≃
      {assignment : Fin code.edgeCount → Fin 2 //
        RightUniform code assignment} where
  toFun selection :=
    ⟨selectionAssignment degrees weights code hcode selection,
      selectionAssignment_rightUniform degrees weights code hcode selection⟩
  invFun assignment :=
    selectionOfUniformAssignment degrees weights code hcode assignment.val
  left_inv := selectionOf_selectionAssignment degrees weights code hcode
  right_inv assignment := by
    apply Subtype.ext
    exact selectionAssignment_of_uniform degrees weights code hcode
      assignment.val assignment.property

/-- The actual finite-palette Holant value can be indexed by one Boolean
choice per graph-edge row. The left exact-one condition tests whether that
choice is a perfect matching of the graph encoded by the bipartite code. -/
theorem holant_palette_eq_edgeSelections
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    holant (palette degrees weights) code =
      ∑ selection : Fin code.right.length → Fin 2,
        let assignment :=
          selectionAssignment degrees weights code hcode selection
        if LeftOneHot code assignment then
          (code.right.map
            (rowValue (palette degrees weights).right assignment)).prod
        else 0 := by
  classical
  let rightTerm (assignment : Fin code.edgeCount → Fin 2) : K :=
    (code.right.map
      (rowValue (palette degrees weights).right assignment)).prod
  let restricted (assignment : Fin code.edgeCount → Fin 2) : K :=
    if LeftOneHot code assignment then rightTerm assignment else 0
  rw [holant_palette_eq_matching_assignments degrees weights code hcode]
  change (∑ assignment : Fin code.edgeCount → Fin 2,
    if IsMatchingAssignment code assignment then rightTerm assignment else 0) = _
  calc
    (∑ assignment : Fin code.edgeCount → Fin 2,
        if IsMatchingAssignment code assignment then
          rightTerm assignment else 0) =
        ∑ assignment ∈
          (Finset.univ : Finset (Fin code.edgeCount → Fin 2)).filter
            (RightUniform code), restricted assignment := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro assignment _
          by_cases hright : RightUniform code assignment
          · simp [restricted, isMatchingAssignment_iff, hright]
          · simp [restricted, isMatchingAssignment_iff, hright]
    _ = ∑ assignment : {assignment : Fin code.edgeCount → Fin 2 //
          RightUniform code assignment}, restricted assignment.val := by
          symm
          simpa only [Finset.subtype_univ] using
            (Finset.sum_subtype_eq_sum_filter
              (s := (Finset.univ :
                Finset (Fin code.edgeCount → Fin 2)))
              (p := RightUniform code) restricted)
    _ = ∑ selection : Fin code.right.length → Fin 2,
          restricted
            (selectionAssignment degrees weights code hcode selection) := by
          exact (Equiv.sum_comp
            (selectionEquiv degrees weights code hcode)
            (fun assignment => restricted assignment.val)).symm
    _ = _ := rfl

end
end SymPlGH.Problem.Matching
