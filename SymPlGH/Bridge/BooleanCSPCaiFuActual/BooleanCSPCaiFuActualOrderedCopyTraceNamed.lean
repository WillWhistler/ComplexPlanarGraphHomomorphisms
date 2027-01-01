module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedCopyTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauSelectedTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauTripleCoordinate

/-!
# Selected trace of a literal original right symbol

The arity induction needs the all-one trace of a named source table,
not an untracked existential gadget. A right palette index gives an
actual corolla with the same ordered table. The selected trace then
has a paid planar substitution back into the original presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

variable {K : Type} [Field K]

/-- A fixed Boolean table named at one physical right-palette index.
The arity and ordered table equalities retain the literal source
label even when another label denotes the same table. -/
structure CaiFuNamedRightTableResource
    (palette : Palette K 2) (n : ℕ)
    (table : (Fin n → Fin 2) → K) where
  label : Fin palette.right.length
  arityEq : (palette.right.get label).arity = n
  tableEq : ∀ bits : Fin n → Fin 2,
    (palette.right.get label).table
      (bits ∘ Fin.cast arityEq) = table bits

/-- The source table's one-vertex actual right boundary. -/
def CaiFuNamedRightTableResource.boundary
    {palette : Palette K 2} {n : ℕ}
    {table : (Fin n → Fin 2) → K}
    (right : CaiFuNamedRightTableResource palette n table) :
    PaletteFormalBoundary palette (fun _ : Fin n => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette true right.label n right.arityEq

/-- A named right table resource has the given table as its boundary value. -/
theorem CaiFuNamedRightTableResource.boundary_table
    {palette : Palette K 2} {n : ℕ}
    {table : (Fin n → Fin 2) → K}
    (right : CaiFuNamedRightTableResource palette n table)
    (bits : Fin n → Fin 2) :
    right.boundary.sourceValue bits = table bits := by
  have hsource : right.boundary.sourceValue =
      fun assignment => (palette.right.get right.label).table
        (assignment ∘ Fin.cast right.arityEq) := by
    simpa [CaiFuNamedRightTableResource.boundary,
      paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette true right.label n right.arityEq)
  rw [hsource]
  exact right.tableEq bits

end SymPlGH.Bridge
