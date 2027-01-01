module

public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapConstruction
public import SymPlGH.Bridge.EvenFullCrossingCapColours
public import SymPlGH.Diagram.OrderedGadgetRectangularOperator
/-!
# Exact iterated finite sum of the actual even cap network

The actual four-port network is evaluated as two descending passes of
adjacent σ-cap contractions. Each pass is a literal finite sum on
boundary tensors. Identifying this iterated sum with the simultaneous
slot-colour sum, and hence with the twisted kernel, remains a finite
reindexing argument.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Reindex a boundary tensor along an equality of port counts. -/
def castUniformValue {old new : ℕ} (hcount : old = new)
    (value : (Fin old → Domain d) → F) :
    (Fin new → Domain d) → F :=
  fun assignment => value (assignment ∘ Fin.cast hcount)

namespace PaletteFormalBoundary

/-- A uniform cast of the port count casts the source value along the same equality. -/
@[simp] theorem sourceValue_castUniform
    {palette : Palette F d} {old new : ℕ}
    (side : Bool)
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin old => side))
    (hcount : old = new) :
    (diagram.castUniform side hcount).sourceValue =
      castUniformValue hcount diagram.sourceValue := by
  simp [castUniform]
  rfl

end PaletteFormalBoundary
end SymPlGH.Bridge
