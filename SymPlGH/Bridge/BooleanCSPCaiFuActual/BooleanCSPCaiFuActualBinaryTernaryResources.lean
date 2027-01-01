module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernaryValue

/-!
# Named resources for Cai–Fu's binary-to-ternary planar gadget

The three-copy table theorem is instantiated with literal labelled
corollas from one physical palette. The left resource is degree-three
Boolean equality, and the right resource is the ordered binary source
table. Their labels and table equations remain explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F]

/-- A listed degree-three copy node on the left shore. -/
structure CaiFuTernaryCopyResource (palette : Palette F 2) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 3
  table : ∀ x y z : Fin 2,
    (palette.left.get label).table
      (![x, y, z] ∘ Fin.cast arityEq) =
        if x = y ∧ y = z then 1 else 0

/-- A listed ordered binary source tensor on the right shore. -/
structure CaiFuBinaryRightResource
    (palette : Palette F 2)
    (matrix : Fin 2 → Fin 2 → F) where
  label : Fin palette.right.length
  arityEq : (palette.right.get label).arity = 2
  table : ∀ x y : Fin 2,
    (palette.right.get label).table
      (![x, y] ∘ Fin.cast arityEq) = matrix x y

/-- The listed copy signature is an actual planar positive corolla. -/
def CaiFuTernaryCopyResource.boundary
    {palette : Palette F 2}
    (copy : CaiFuTernaryCopyResource palette) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette false copy.label 3 copy.arityEq

/-- The listed binary signature is an actual planar negative corolla. -/
def CaiFuBinaryRightResource.boundary
    {palette : Palette F 2}
    {matrix : Fin 2 → Fin 2 → F}
    (binary : CaiFuBinaryRightResource palette matrix) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette true binary.label 2 binary.arityEq

/-- The ternary copy resource has the ternary equality as its boundary value. -/
theorem CaiFuTernaryCopyResource.boundary_table
    {palette : Palette F 2}
    (copy : CaiFuTernaryCopyResource palette)
    (x y z : Fin 2) :
    copy.boundary.sourceValue ![x, y, z] =
      if x = y ∧ y = z then 1 else 0 := by
  have hsource : copy.boundary.sourceValue =
      fun assignment => (palette.left.get copy.label).table
        (assignment ∘ Fin.cast copy.arityEq) := by
    simpa [CaiFuTernaryCopyResource.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false copy.label 3 copy.arityEq)
  rw [hsource]
  exact copy.table x y z

/-- The binary right resource has the given matrix as its boundary value. -/
theorem CaiFuBinaryRightResource.boundary_table
    {palette : Palette F 2}
    {matrix : Fin 2 → Fin 2 → F}
    (binary : CaiFuBinaryRightResource palette matrix)
    (x y : Fin 2) :
    binary.boundary.sourceValue ![x, y] = matrix x y := by
  have hsource : binary.boundary.sourceValue =
      fun assignment => (palette.right.get binary.label).table
        (assignment ∘ Fin.cast binary.arityEq) := by
    simpa [CaiFuBinaryRightResource.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette true binary.label 2 binary.arityEq)
  rw [hsource]
  exact binary.table x y

/-- One named planar boundary with the source binary tensor's
symmetric three-copy table at every ordered output word. -/
def CaiFuBinaryRightResource.ternaryBoundary
    {palette : Palette F 2}
    {matrix : Fin 2 → Fin 2 → F}
    (binary : CaiFuBinaryRightResource palette matrix)
    (copy : CaiFuTernaryCopyResource palette) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  caiFuActualBinaryTernaryBoundary palette copy.boundary binary.boundary

end SymPlGH.Bridge
