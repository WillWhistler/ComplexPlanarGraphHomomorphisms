module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue

/-!
# Left-colour restriction by actual unary marks

A fixed word of actual unary fields whose table product is `1` on a
support and `0` off it removes unsupported left assignments. The word
is placed at every left vertex, including isolates. The graph and all
pre-existing mark occurrences are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Restrict the left colour set through a specified enumeration of its
support. Unary labels retain their original order and multiplicity. -/
def restrictedLeftPresentation
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x}) :
    Presentation l q where
  field := P.field
  block := fun x y => P.block (e x).val y
  leftFields := P.leftFields.map (fun f x => f (e x).val)
  rightFields := P.rightFields

/-- Put the actual support mark after every existing left mark list.
Every right mark and every edge occurrence stays in place. -/
def addLeftSupportMark
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (mark : Fin P.leftFields.length)
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    FieldedInput P := by
  let Q := restrictedLeftPresentation P T e
  have hleft : Q.leftFields.length = P.leftFields.length := by
    simp [Q, restrictedLeftPresentation]
  exact {
    graph := input.graph
    leftMarks := fun v =>
      (input.leftMarks v).map (Fin.cast hleft) ++ [mark]
    rightMarks := input.rightMarks
  }

/-- Append the same fixed word of actual left unary labels at every vertex. -/
def addLeftSupportMarkWord
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    FieldedInput P := by
  let Q := restrictedLeftPresentation P T e
  have hleft : Q.leftFields.length = P.leftFields.length := by
    simp [Q, restrictedLeftPresentation]
  exact {
    graph := input.graph
    leftMarks := fun v =>
      (input.leftMarks v).map (Fin.cast hleft) ++ marks
    rightMarks := input.rightMarks
  }

end SymPlGH.TwoSorted
