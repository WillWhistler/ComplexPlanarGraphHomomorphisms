module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorLastCollar

/-!
# Exact inversion collar for a mixed actual boundary

Attaching a unit-weight group inversion cap to the final port flips
its shore and inverts the corresponding coordinate label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Group inversion expressed in the palette's finite state basis. -/
def groupInverseLabel (basis : G ≃ Domain d) (a : Domain d) : Domain d :=
  basis ((basis.symm a)⁻¹)

/-- Inverting labels twice is the identity. -/
@[simp] theorem groupInverseLabel_involutive
    (basis : G ≃ Domain d) (a : Domain d) :
    groupInverseLabel basis (groupInverseLabel basis a) = a := by
  simp [groupInverseLabel]

end SymPlGH.Bridge
