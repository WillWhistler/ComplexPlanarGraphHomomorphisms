module

public import SymPlGH.Diagram.OrderedGadgetOperatorFamily
public import SymPlGH.Core.ProjectiveFrame

/-!
# Actual projective frames of a planar gadget class

Only admitted gadgets contribute to these frames. In particular, finite
type here is a finiteness property of actual values and is not a finiteness
property of the linear span or of a visible quotient.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {F : Type u} [Field F] {d : ℕ}
variable (C : RectangularGadgetClass F d)

/-- Matrices of admitted gadgets at a typed rectangular boundary. -/
def RectangularGadgetClass.actualOperators (input output : ℕ) :
    Set (Matrix (Fin output → Domain d) (Fin input → Domain d) F) :=
  Set.range (fun g : {g : OrderedGadget F d (input + output) //
      g ∈ C.allowed input output} => g.val.rectangularOperatorMatrix)

/-- The zero ray is included if an admitted gadget evaluates to zero. -/
def RectangularGadgetClass.actualFrame (input output : ℕ) :
    Set (Submodule F
      (Matrix (Fin output → Domain d) (Fin input → Domain d) F)) :=
  projectiveRay F '' C.actualOperators input output

/-- Finiteness of the standard rectangular boundaries. A palette's full
finite planar type additionally quantifies over arbitrary typed words. -/
def RectangularGadgetClass.FiniteRectangularType : Prop :=
  ∀ input output, (C.actualFrame input output).Finite

/-- The actual square matrices form a monoid under planar vertical gluing. -/
def RectangularGadgetClass.actualSquareMonoid (width : ℕ) :
    Submonoid (Matrix (Fin width → Domain d) (Fin width → Domain d) F) where
  carrier := C.actualOperators width width
  one_mem' := by
    refine ⟨⟨identity F d width, C.identity_mem width⟩, ?_⟩
    simp [rectangularOperatorMatrix_square, operatorMatrix_identity]
  mul_mem' := by
    intro X Y hX hY
    obtain ⟨⟨first, hfirst⟩, rfl⟩ := hY
    obtain ⟨⟨second, hsecond⟩, rfl⟩ := hX
    refine ⟨⟨first.rectangularVerticalCompose second,
      C.compose_mem hfirst hsecond⟩, ?_⟩
    exact rectangularOperatorMatrix_rectangularVerticalCompose first second

/-- The projective frame of the actual square monoid is the actual frame. -/
theorem RectangularGadgetClass.actualSquare_projectiveFrame (width : ℕ) :
    (C.actualSquareMonoid width).projectiveFrame F =
      C.actualFrame width width := rfl

/-- Finite actual square frames force every actual invertible operator to
have projectively finite order. -/
theorem RectangularGadgetClass.exists_projective_torsion
    (hfinite : C.FiniteRectangularType) (width : ℕ)
    {M : Matrix (Fin width → Domain d) (Fin width → Domain d) F}
    (hactual : M ∈ C.actualOperators width width)
    (hinvertible : IsUnit M) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fˣ,
      M ^ n = (c : F) • (1 : Matrix
        (Fin width → Domain d) (Fin width → Domain d) F) := by
  exact (C.actualSquareMonoid width).exists_projective_torsion F
    (C.actualSquare_projectiveFrame width ▸ hfinite width width)
    hactual hinvertible

end SymPlGH.Diagram.OrderedGadget
