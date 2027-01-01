module

public import SymPlGH.Bridge.Palette.PaletteFormalClosure
/-!
# Rectangularizing a standard boundary tensor

An ordered tensor with a homogeneous input block followed by a
homogeneous output block is the same data as its rectangular operator
matrix. The equivalence identifies the actual fixed-palette generator
sets and their linear spans, without claiming that arbitrary span vectors
are actual gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
variable {F : Type} [Field F] {d : ℕ}

/-- Read a rectangular matrix back as an ordered tensor. -/
def tensorizeLinear (a b : ℕ) :
    Matrix (Fin b → Domain d) (Fin a → Domain d) F →ₗ[F]
      boundaryTensor (F := F) (d := d) (a+b) where
  toFun M assignment :=
    M (rectangularOperatorRow a b assignment)
      (rectangularOperatorColumn a b assignment)
  map_add' := by intro x y; funext assignment; rfl
  map_smul' := by intro scalar x; funext assignment; rfl

/-- Rectangularization is a linear equivalence on the whole tensor space. -/
def rectangularizeEquiv (a b : ℕ) :
    boundaryTensor (F := F) (d := d) (a+b) ≃ₗ[F]
      Matrix (Fin b → Domain d) (Fin a → Domain d) F where
  toLinearMap := rectangularizeLinear (F := F) (d := d) a b
  invFun := tensorizeLinear (F := F) (d := d) a b
  left_inv := by
    intro tensor
    funext assignment
    simp only [tensorizeLinear, rectangularizeLinear, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [rectangularOperatorAssignment_split]
  right_inv := by
    intro M
    ext row column
    change M (rectangularOperatorRow a b
      (rectangularOperatorAssignment a b row column))
      (rectangularOperatorColumn a b
        (rectangularOperatorAssignment a b row column)) = M row column
    have hr : rectangularOperatorRow a b
        (rectangularOperatorAssignment a b row column) = row := by
      funext i
      exact rectangularOperatorAssignment_row a b row column i
    have hc : rectangularOperatorColumn a b
        (rectangularOperatorAssignment a b row column) = column := by
      funext i
      exact rectangularOperatorAssignment_column a b row column i
    rw [hr, hc]


/-- Every actual standard-word tensor is a rectangular admitted gadget
reading, and conversely. -/
theorem actualRectangularValues_eq_image
    (palette : Palette F d) (a b : ℕ) :
    actualRectangularValues palette a b =
      rectangularizeLinear (F := F) (d := d) a b ''
        actualBoundaryValues palette (a+b)
          (PaletteFlagGadget.standardColour a b) := by
  apply Set.Subset.antisymm
  · exact actualRectangularValues_subset_rectangularize palette a b
  · intro value hvalue
    obtain ⟨tensor, htensor, rfl⟩ := hvalue
    obtain ⟨gadget, hplanar, ⟨cert, hstandard⟩, rfl⟩ :=
      (mem_actualBoundaryValues_iff palette (a+b)
        (PaletteFlagGadget.standardColour a b) tensor).mp htensor
    apply (mem_actualRectangularValues_iff palette a b _).mpr
    exact ⟨gadget, ⟨hplanar, cert, hstandard⟩, rfl⟩

/-- The full spans of actual values agree under rectangularization. -/
def paletteRectangularSpanEquiv
    (palette : Palette F d) (a b : ℕ) :
    paletteBoundarySpan palette (PaletteFlagGadget.standardColour a b) ≃ₗ[F]
      (paletteRectangularGadgetClass palette).operatorSpan a b := by
  let span := Submodule.span F (actualBoundaryValues palette (a+b)
    (PaletteFlagGadget.standardColour a b))
  have hspan :
      Submodule.map (rectangularizeEquiv (F := F) (d := d) a b).toLinearMap
        span =
        (paletteRectangularGadgetClass palette).operatorSpan a b := by
    rw [Submodule.map_span]
    change Submodule.span F
      (rectangularizeLinear (F := F) (d := d) a b ''
        actualBoundaryValues palette (a+b)
          (PaletteFlagGadget.standardColour a b)) = _
    rw [← actualRectangularValues_eq_image]
    rfl
  exact ((rectangularizeEquiv (F := F) (d := d) a b).submoduleMap
      span).trans
      (LinearEquiv.ofEq _ _ hspan)

/-- Transport a boundary tensor across an equality of port counts. -/
def castBoundaryTensor {m n : ℕ} (h : m = n) :
    boundaryTensor (F := F) (d := d) m ≃ₗ[F]
      boundaryTensor (F := F) (d := d) n := by
  cases h
  exact LinearEquiv.refl F _

/-- Casting a boundary tensor along an equality of port counts. -/
theorem castBoundaryTensor_apply {m n : ℕ} (h : m = n)
    (tensor : boundaryTensor (F := F) (d := d) m)
    (assignment : Fin n → Domain d) :
    castBoundaryTensor (F := F) (d := d) h tensor assignment =
      tensor (assignment ∘ Fin.cast h) := by
  cases h
  rfl

/-- Casting along an equality of port counts preserves the actual boundary values. -/
theorem actualBoundaryValues_cast {m n : ℕ} (palette : Palette F d)
    (h : m = n) (word : Fin m → Bool) :
    castBoundaryTensor (F := F) (d := d) h ''
      actualBoundaryValues palette m word =
      actualBoundaryValues palette n (word ∘ Fin.cast h.symm) := by
  cases h
  change (id '' actualBoundaryValues palette m word) =
    actualBoundaryValues palette m word
  exact Set.image_id _


/-- The rectangular span equivalence reshapes the tensor. -/
@[simp] theorem paletteRectangularSpanEquiv_apply_val
    (palette : Palette F d) (a b : ℕ)
    (x : paletteBoundarySpan palette
      (PaletteFlagGadget.standardColour a b)) :
    ((paletteRectangularSpanEquiv palette a b) x).val =
      rectangularizeLinear (F := F) (d := d) a b x.val := rfl

end SymPlGH.Bridge
