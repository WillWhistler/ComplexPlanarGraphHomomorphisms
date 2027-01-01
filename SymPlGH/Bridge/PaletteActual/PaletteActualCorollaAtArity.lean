module

public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary

/-!
# An actual palette corolla at a specified arity

An equality between a named signature's arity and a desired port
count transports the actual corolla boundary without changing its
underlying tensor. This lets a full-crossing palette member be used
as the actual host of a cap schedule while keeping the resource
hypothesis explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- The corolla boundary of a palette signature at its arity. -/
def paletteCorollaBoundaryAtArity
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (arity : ℕ)
    (harity : ((paletteSide palette side).get index).arity = arity) :
    PaletteFormalBoundary palette (fun _ : Fin arity => !side) :=
  (paletteCorollaBoundary palette side index).castUniform (!side) harity

/-- The corolla of a palette symbol at its arity has the symbol's table as its value. -/
theorem paletteCorollaBoundaryAtArity_sourceValue
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (arity : ℕ)
    (harity : ((paletteSide palette side).get index).arity = arity) :
    (paletteCorollaBoundaryAtArity palette side index arity harity).sourceValue =
      fun assignment =>
        ((paletteSide palette side).get index).table
          (assignment ∘ Fin.cast harity) := by
  simp [paletteCorollaBoundaryAtArity,
    paletteCorollaBoundary_sourceValue]
  rfl

/-- The exact table equation required to use one named signature as
an actual host or cap resource. -/
theorem paletteCorollaBoundaryAtArity_sourceValue_eq
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (arity : ℕ)
    (harity : ((paletteSide palette side).get index).arity = arity)
    (target : (Fin arity → Domain d) → F)
    (htable : ∀ assignment,
      ((paletteSide palette side).get index).table
          (assignment ∘ Fin.cast harity) = target assignment) :
    (paletteCorollaBoundaryAtArity palette side index arity harity).sourceValue =
      target := by
  rw [paletteCorollaBoundaryAtArity_sourceValue]
  funext assignment
  exact htable assignment

end PaletteFormalBoundary
end SymPlGH.Bridge
