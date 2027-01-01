module

public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Named left copy rows as actual positive planar boundaries

A listed left `EQ₁` row and a listed left `EQ₂` row each give a
one-vertex planar corolla. Their boundary tables are exactly the
all-one unary and binary equality tables, with no projective scale.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F]

/-- A named left degree-one Boolean copy row. -/
structure CaiFuNamedLeftCopyOne (palette : Palette F 2) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 1
  table : ∀ state : Fin 2,
    (palette.left.get label).table
      (![state] ∘ Fin.cast arityEq) = 1

/-- A named left degree-two Boolean equality row. -/
structure CaiFuNamedLeftCopyTwo (palette : Palette F 2) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 2
  table : ∀ first second : Fin 2,
    (palette.left.get label).table
      (![first, second] ∘ Fin.cast arityEq) =
        if first = second then 1 else 0

/-- The degree-one copy row is a positive one-port corolla. -/
def CaiFuNamedLeftCopyOne.boundary
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyOne palette) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette false copy.label 1 copy.arityEq

/-- The degree-two copy row is a positive two-port corolla. -/
def CaiFuNamedLeftCopyTwo.boundary
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyTwo palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette false copy.label 2 copy.arityEq

/-- The named left `EQ₁` corolla has the constant value one. -/
theorem CaiFuNamedLeftCopyOne.boundary_table
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyOne palette)
    (state : Fin 2) :
    copy.boundary.sourceValue ![state] = 1 := by
  have hsource : copy.boundary.sourceValue =
      fun assignment => (palette.left.get copy.label).table
        (assignment ∘ Fin.cast copy.arityEq) := by
    simpa [CaiFuNamedLeftCopyOne.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false copy.label 1 copy.arityEq)
  rw [hsource]
  exact copy.table state

/-- The named left `EQ₂` corolla has the binary equality as its value. -/
theorem CaiFuNamedLeftCopyTwo.boundary_table
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyTwo palette)
    (first second : Fin 2) :
    copy.boundary.sourceValue ![first, second] =
      if first = second then 1 else 0 := by
  have hsource : copy.boundary.sourceValue =
      fun assignment => (palette.left.get copy.label).table
        (assignment ∘ Fin.cast copy.arityEq) := by
    simpa [CaiFuNamedLeftCopyTwo.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false copy.label 2 copy.arityEq)
  rw [hsource]
  exact copy.table first second

/-- The one-port table belongs to the actual positive boundary values. -/
theorem CaiFuNamedLeftCopyOne.boundary_mem
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyOne palette) :
    copy.boundary.sourceValue ∈
      actualBoundaryValues palette 1 ![true] := by
  have hword : (fun _ : Fin 1 => true) = ![true] := by
    funext port
    fin_cases port
    rfl
  simpa only [← hword] using copy.boundary.sourceValue_mem

/-- The two-port equality table belongs to the actual positive
boundary values. -/
theorem CaiFuNamedLeftCopyTwo.boundary_mem
    {palette : Palette F 2}
    (copy : CaiFuNamedLeftCopyTwo palette) :
    copy.boundary.sourceValue ∈
      actualBoundaryValues palette 2 ![true, true] := by
  have hword : (fun _ : Fin 2 => true) = ![true, true] := by
    funext port
    fin_cases port <;> rfl
  simpa only [← hword] using copy.boundary.sourceValue_mem

end SymPlGH.Bridge
