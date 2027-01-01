module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalVertexCoverage

/-!
# Side counts from complete physical vertex provenance

The final physical vertex roster is the disjoint union of surviving
base-palette host vertices and vertices inserted by the actual gadget
elimination. Restricting that equivalence to the right shore gives an
exact row-count identity, independent of source occurrence numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- `PhysicalBaseVertex P newLeft newRight host` is finite. -/
noncomputable instance physicalBaseVertexFintype
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    Fintype (PhysicalBaseVertex P newLeft newRight host) := by
  letI : Finite (PhysicalBaseVertex P newLeft newRight host) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

/-- `PhysicalInsertedOrigin P newLeft newRight family host` is finite. -/
noncomputable instance physicalInsertedOriginFintype
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    Fintype (PhysicalInsertedOrigin P newLeft newRight family host) := by
  letI : Finite (PhysicalInsertedOrigin P newLeft newRight family host) :=
    Finite.of_injective (fun origin => origin.finalVertex)
      (fun _ _ h => PhysicalInsertedOrigin.finalVertex_injective
        P newLeft newRight h)
  exact Fintype.ofFinite _

end SymPlGH.Bridge
