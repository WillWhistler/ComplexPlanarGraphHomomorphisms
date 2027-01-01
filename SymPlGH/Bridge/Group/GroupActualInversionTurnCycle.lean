module

public import SymPlGH.Bridge.Group.GroupActualInversionTurnValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Core.Finite.FiniteCyclicTurnValues

/-!
# All-port inversion turns for actual mixed boundaries

Unit group-inversion cups and caps on opposite shores let every
boundary port be turned once. The physical circuit complements the
shore word and inverts every coordinate label, while preserving their
original order. No equality cap is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Actual unit inversion cups and caps at both shores. -/
structure ActualGroupInversionCaps (palette : Palette F d)
    (basis : G ≃ Domain d) where
  cap : (side : Bool) → PaletteFormalBoundary palette
    (fun _ : Fin 2 => !side)
  value : ∀ side (pair : Fin 2 → Domain d),
    (cap side).sourceValue pair =
      if basis.symm (pair 0) * basis.symm (pair 1) = 1
      then 1 else 0

end SymPlGH.Bridge
