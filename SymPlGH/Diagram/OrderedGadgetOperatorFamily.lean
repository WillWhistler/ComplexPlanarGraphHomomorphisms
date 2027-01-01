module

public import SymPlGH.Diagram.OrderedGadgetRectangularVertical
public import SymPlGH.Diagram.OrderedGadgetIdentity
public import SymPlGH.Core.Matrix.MatrixOperatorFamily

/-!
# From planar gadget classes to matrix operator families

An admissible class of ordered gadgets supplies a planar identity at each
width and is closed under rectangular vertical gluing. Taking the linear
span of its matrix readings gives a `MatrixOperatorFamily`. This construction
keeps the gadget-level closure obligations explicit for any palette
class; the class of all planar gadgets is a concrete instance.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

/-- A class of planar gadgets closed under identities and composable
rectangular vertical gluing. Membership can impose further restrictions,
such as allowed local signatures and typed boundary conditions. -/
structure RectangularGadgetClass (F : Type u) [Field F] (d : ℕ) where
  allowed : (input output : ℕ) →
    Set (OrderedGadget F d (input + output))
  planar : ∀ {input output : ℕ}
      {gadget : OrderedGadget F d (input + output)},
    gadget ∈ allowed input output → gadget.IsComponentwiseOuterPlane
  identity_mem : ∀ width,
    identity F d width ∈ allowed width width
  compose_mem : ∀ {a b c : ℕ}
      {first : OrderedGadget F d (a + b)}
      {second : OrderedGadget F d (b + c)},
    first ∈ allowed a b → second ∈ allowed b c →
      first.rectangularVerticalCompose second ∈ allowed a c

namespace RectangularGadgetClass

variable {F : Type u} [Field F] {d : ℕ}
variable (C : RectangularGadgetClass F d)

/-- The field-linear span of matrices read from admitted gadgets. -/
def operatorSpan (input output : ℕ) :
    Submodule F
      (Matrix (Fin output → Domain d) (Fin input → Domain d) F) :=
  Submodule.span F
    (Set.range (fun g : {g : OrderedGadget F d (input + output) //
        g ∈ C.allowed input output} =>
      g.val.rectangularOperatorMatrix))

end RectangularGadgetClass

end SymPlGH.Diagram.OrderedGadget
