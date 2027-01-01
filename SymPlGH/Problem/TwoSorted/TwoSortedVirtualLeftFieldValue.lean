module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkValue

/-!
# Substituting a fixed word for a virtual left unary field

A virtual unary is the product of a fixed word of actual palette fields.
Every occurrence of the virtual field can be replaced by that word at
the same vertex. This changes neither the plane graph nor its value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Product table of a fixed word of actual left fields. -/
def virtualLeftField {r q : ℕ} (P : Presentation r q)
    (marks : List (Fin P.leftFields.length)) (x : Fin r) : P.field.K :=
  (marks.map (fun mark => P.leftFields.get mark x)).prod

/-- Extend a palette by the unary product of a fixed actual word. -/
def appendVirtualLeftField {r q : ℕ} (P : Presentation r q)
    (marks : List (Fin P.leftFields.length)) : Presentation r q where
  field := P.field
  block := P.block
  leftFields := P.leftFields ++ [virtualLeftField P marks]
  rightFields := P.rightFields

/-- Each old label expands to itself; the extra label expands to the
fixed word of actual labels. -/
def expandVirtualLeftLabel {r q : ℕ} (P : Presentation r q)
    (marks : List (Fin P.leftFields.length))
    (label : Fin (appendVirtualLeftField P marks).leftFields.length) :
    List (Fin P.leftFields.length) :=
  if h : label.val < P.leftFields.length then [⟨label.val, h⟩] else marks

/-- Replace every virtual unary occurrence by its fixed actual word. -/
def substituteVirtualLeftField {r q : ℕ} (P : Presentation r q)
    (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (appendVirtualLeftField P marks)) : FieldedInput P where
  graph := input.graph
  leftMarks := fun v =>
    (input.leftMarks v).flatMap (expandVirtualLeftLabel P marks)
  rightMarks := input.rightMarks

end SymPlGH.TwoSorted
