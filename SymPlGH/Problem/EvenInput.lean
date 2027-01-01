module

public import SymPlGH.Problem.SelectorPresentation
public import SymPlGH.Statement.PlanarCountingEncodingProperties

/-!
# The even-degree planar GH promise

`Pl-GH^ev` uses the same plane multigraph word as ordinary GH, restricted to
graphs where every vertex has even incidence degree. A loop contributes two
and therefore preserves parity. No embedding or parity certificate is added
to the query word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Public plane graph inputs with all degrees even. -/
abbrev EvenPlaneInput :=
  {input : PlaneGraphInput //
    GraphCode.EvenDegree input.val (Classical.choose input.property)}

/-- The public word of an even input. -/
def encodeEvenPlaneInput (input : EvenPlaneInput) : List Alphabet :=
  encodePlaneGraphInput input.val

/-- The value of an even input. -/
noncomputable def evenValue {q : ℕ}
    (P : Presentation q) (input : EvenPlaneInput) : P.field.K :=
  value P input.val

/-- On the actual even-degree promise, the finite selector presentation
evaluates to the fixed vertex factor times the original GH value. -/
theorem selectorPresentation_value_on_even {q : ℕ}
    (P : Presentation q) (input : EvenPlaneInput) :
    value (selectorPresentation P) input.val =
      (2 : P.field.K) ^ input.val.val.vertices * evenValue P input := by
  rw [selectorPresentation_value_eq_evenValue,
    ite_eq_left input.property]
  rfl

/-- The selector evaluates to zero on a plane graph outside the even-degree
promise. -/
theorem selectorPresentation_value_off_even {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (hodd : ¬GraphCode.EvenDegree input.val
      (Classical.choose input.property)) :
    value (selectorPresentation P) input = 0 := by
  rw [selectorPresentation_value_eq_evenValue,
    ite_eq_right hodd]
  rfl

end SymPlGH.GHStatement
