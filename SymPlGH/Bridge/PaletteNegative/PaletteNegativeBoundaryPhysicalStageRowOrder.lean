module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginCoverage

/-!
# Ordered physical rows from the actual gadget stages

The official foreign-label scanner selects one gadget at each occurrence.
The cumulative origin records its depth and its original local vertex
index. These equations connect the stage-wise coverage equivalence to
the final recovered row order, including repeated source labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- Numeric vertex index in the selected gadget, independent of how
many earlier substitutions lead to this stage. -/
noncomputable def GadgetVertex.index
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host ordinal) :
    GadgetVertex P newLeft newRight family stage → ℕ :=
  match stage with
  | .now _ => fun vertex => vertex.val
  | .later _ rest => GadgetVertex.index rest

/-- The cumulative origin remembers the original numeric vertex index
within the gadget chosen at this scanner stage. -/
theorem toOrigin_localVertexIndex
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host ordinal)
    (vertex : GadgetVertex P newLeft newRight family stage) :
    (toOrigin P newLeft newRight family stage vertex).localVertexIndex =
      GadgetVertex.index P newLeft newRight family stage vertex := by
  induction stage with
  | now hpositive =>
      rfl
  | later hpositive rest ih =>
      exact ih vertex

end PhysicalInsertionStage

end SymPlGH.Bridge
