module

public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramLayeredBranches

/-!
# Ordered four-block route for the amplitude-Gram circuit

The rectangular source stage outputs `[x₁,x₂,a,b]`, while the two
translated effects consume `[x₁,a,x₂,b]`. This fixed cable route
is one actual projective permutation resource. For positive width it
can be implemented by a fixed adjacent-swap word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}

/-- Reorder four cable blocks from `[x₁,x₂,a,b]` to
`[x₁,a,x₂,b]`. The definition uses only public ordered boundaries. -/
def cableGramInterleaveAssignment
    (width : ℕ)
    (column : Fin ((width + width) + (width + width)) → Domain d) :
    Fin ((width + width) + (width + width)) → Domain d :=
  let source := column ∘ Fin.castAdd (width + width)
  let boundary := column ∘ Fin.natAdd (width + width)
  Fin.append
    (Fin.append (source ∘ Fin.castAdd width)
      (boundary ∘ Fin.castAdd width))
    (Fin.append (source ∘ Fin.natAdd width)
      (boundary ∘ Fin.natAdd width))

/-- An actual fixed route with one constant projective scalar.
At width zero this can be the empty identity. For positive width,
the route can be implemented by a fixed adjacent-swap word. -/
structure ActualCableGramInterleaveRoute
    (palette : Palette F d) (width : ℕ) where
  code : OrderedGadget F d
    (((width + width) + (width + width)) +
      ((width + width) + (width + width)))
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed
      ((width + width) + (width + width))
      ((width + width) + (width + width))
  scalar : Fˣ
  table : ∀ row column :
      Fin ((width + width) + (width + width)) → Domain d,
    code.rectangularOperatorMatrix row column =
      if row = cableGramInterleaveAssignment width column
      then (scalar : F) else 0

end SymPlGH.Bridge
