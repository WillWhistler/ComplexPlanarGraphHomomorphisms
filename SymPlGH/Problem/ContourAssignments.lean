module

public import SymPlGH.Bridge.Palette.PaletteOrdinaryResidualContour
public import SymPlGH.Problem.TreeWireSums

/-!
# Assignments along a cut contour

Reading the ordered labels of a split contour reads its three
intervals in order. Changing a wire colour affects only the
positions carrying the selected occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph.Kasteleyn SymPlGH.Bridge

/-- The length of `front ++ (middle ++ back)` is `front.length + (middle.length + back.length)`. -/
theorem contour_word_length {A : Type} (front middle back : List A) :
    (front ++ (middle ++ back)).length = front.length + (middle.length + back.length) := by
  simp only [List.length_append]

/-- The contour assignment of `front ++ (middle ++ back)`, after the length cast, is the
    concatenation of the three contour assignments. -/
theorem contour_word_assignment {A B : Type} (front middle back : List A) (pins : A → B) :
    contourAssignment (front ++ (middle ++ back)) pins ∘
      Fin.cast (contour_word_length front middle back).symm =
        Fin.append (contourAssignment front pins)
          (Fin.append (contourAssignment middle pins) (contourAssignment back pins)) := by
  have two := contourAssignment_append front (middle ++ back) pins
  calc
    _ = (contourAssignment (front ++ (middle ++ back)) pins ∘
        Fin.cast (List.length_append (as := front) (bs := middle ++ back)).symm) ∘
          Fin.cast (congrArg (front.length + ·)
            (List.length_append (as := middle) (bs := back)).symm) := rfl
    _ = _ := by
      rw [two,← Fin.append_cast_right,contourAssignment_append]
      exact List.length_append.symm

/-- The contour assignment of a single dart is the constant function with value its pin. -/
theorem contourAssignment_singleton {A B : Type} (a : A) (pins : A → B) :
    contourAssignment [a] pins = fun _ : Fin 1 => pins a := by
  funext i
  fin_cases i
  rfl

/-- If no dart of the word lies on the wire `e`, recolouring `e` does not change the contour
    assignment. -/
theorem contourAssignment_away {E C : Type} [DecidableEq E] (word : List (Dart E)) {e : E}
    (away : ∀ a ∈ word, a.1 ≠ e) (pins : Dart E → C) (c : C) :
    contourAssignment word (setWireColour pins e c) = contourAssignment word pins := by
  funext i
  exact setWireColour_away pins c (away _ (List.get_mem _ _))

end SymPlGH
