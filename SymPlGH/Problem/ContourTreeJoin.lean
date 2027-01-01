module

public import SymPlGH.Problem.Graph.GraphResidualContraction
public import SymPlGH.Problem.ContourAssignments

/-!
# Joining a child contour at its parent occurrence

The opened ports of the child replace its parent slot in the
ordered row. The join sums the colour of that one tree edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph.Kasteleyn SymPlGH.Bridge
open scoped BigOperators

variable {E C K : Type} [Fintype C] [Field K] [DecidableEq E]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)}

/-- Each exposed child word replaces one occurrence of the parent
row. All other ports retain their original cyclic order. -/
theorem exists_childContourJoin (front back child : List (Dart E)) (e : E) (side : Bool)
    (frontAway : ∀ a ∈ front, a.1 ≠ e) (backAway : ∀ a ∈ back, a.1 ≠ e)
    (childAway : ∀ a ∈ child, a.1 ≠ e)
    (D : OrderedGraphDisk conjugate tables (front ++ (e,side) :: back).length)
    (R : OrderedGraphDisk conjugate tables ((e,!side) :: child).length) :
    ∃ joined : OrderedGraphDisk conjugate tables (front ++ (child ++ back)).length,
      ∀ pins : Dart E → C,
        joined.tensor (contourAssignment (front ++ (child ++ back)) pins) =
          ∑ c : C,
            D.tensor (contourAssignment (front ++ (e,side) :: back) (setWireColour pins e c)) *
            R.tensor (contourAssignment ((e,!side) :: child) (setWireColour pins e c)) := by
  let dw := contour_word_length front [(e,side)] back
  let childWidth := (List.length_append (as := [(e,!side)]) (bs := child))
  let jw := contour_word_length front child back
  let parent := D.castPortCount dw
  let branch := R.castPortCount childWidth
  let merged := parent.replacePort branch
  refine ⟨merged.castPortCount jw.symm,?_⟩
  intro pins
  rw [OrderedGraphDisk.tensor_castPortCount]
  rw [show contourAssignment (front ++ (child ++ back)) pins ∘ Fin.cast jw.symm =
    Fin.append (contourAssignment front pins)
      (Fin.append (contourAssignment child pins) (contourAssignment back pins)) from
    contour_word_assignment front child back pins]
  rw [OrderedGraphDisk.tensor_replacePort]
  apply Finset.sum_congr rfl
  intro c _
  have parentPins :
     contourAssignment (front ++ (e,side) :: back) (setWireColour pins e c) ∘ Fin.cast dw.symm =
       Fin.append (contourAssignment front pins)
         (Fin.append (fun _ : Fin 1 => c) (contourAssignment back pins)) := by
    rw [show contourAssignment (front ++ (e,side) :: back) (setWireColour pins e c) ∘
      Fin.cast dw.symm =
      Fin.append (contourAssignment front (setWireColour pins e c))
        (Fin.append (contourAssignment [(e,side)] (setWireColour pins e c))
          (contourAssignment back (setWireColour pins e c))) from
      contour_word_assignment front [(e,side)] back _]
    rw [contourAssignment_away front frontAway,contourAssignment_away back backAway,
      contourAssignment_singleton,setWireColour_at]
  have childPins :
      contourAssignment ((e,!side) :: child) (setWireColour pins e c) ∘ Fin.cast childWidth.symm =
        Fin.append (fun _ : Fin 1 => c) (contourAssignment child pins) := by
    have read := contourAssignment_append [(e,!side)] child (setWireColour pins e c)
    rw [contourAssignment_singleton,setWireColour_at,contourAssignment_away child childAway] at read
    exact read
  simp only [parent,branch,OrderedGraphDisk.tensor_castPortCount,← parentPins,← childPins]
  rfl

end SymPlGH
