module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBox
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary

/-!
# Attaching a selected binary palette signature

A binary signature listed on either palette shore supplies an actual
two-port corolla. Its boundary legs have the opposite shore, so it can
be attached at an exposed host leg on the signature's shore.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- A selected binary palette signature, with its stated arity
transported to the two-port boundary type. -/
def twoPortPaletteCorolla
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (harity : ((paletteSide palette side).get index).arity = 2) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => !side) :=
  (paletteCorollaBoundary palette side index).castPortCount harity

/-- The selected corolla's value is the listed signature table with
only the arity cast on its assignment. -/
theorem twoPortPaletteCorolla_sourceValue
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (harity : ((paletteSide palette side).get index).arity = 2)
    (assignment : Fin 2 → Domain d) :
    (twoPortPaletteCorolla palette side index harity).sourceValue
      assignment =
      ((paletteSide palette side).get index).table
        (assignment ∘ Fin.cast harity) := by
  have hcast := sourceValue_castPortCount harity
    (paletteCorollaBoundary palette side index)
  have hvalue := paletteCorollaBoundary_sourceValue
    palette side index
  exact (congrArg (fun value => value assignment) hcast).trans
    (congrArg (fun value => value (assignment ∘ Fin.cast harity)) hvalue)

/-- A binary source signature in the palette admits an actual planar
two-port box with exactly that table. -/
theorem exists_twoPortPaletteCorolla_of_mem
    (palette : Palette F d) (side : Bool)
    (signature : Statement.Signature F d)
    (hmem : signature ∈ paletteSide palette side)
    (harity : signature.arity = 2) :
    ∃ box : PaletteFormalBoundary palette (fun _ : Fin 2 => !side),
      ∀ assignment : Fin 2 → Domain d,
        box.sourceValue assignment =
          signature.table (assignment ∘ Fin.cast harity) := by
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hmem
  subst signature
  exact ⟨twoPortPaletteCorolla palette side index harity,
    twoPortPaletteCorolla_sourceValue palette side index harity⟩

end PaletteFormalBoundary
end SymPlGH.Bridge
