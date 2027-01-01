module

public import SymPlGH.Bridge.Palette.PaletteOrdinaryContractionNormGroup
public import SymPlGH.Diagram.CodeClosedEdgeCutFlagColour
public import SymPlGH.Diagram.CodeClosedEdgeCutReglueValue
public import SymPlGH.Diagram.OrderedGadgetClosedEdgeCut

/-!
# Exact adjacent cap and closed-edge recovery

Closing an actual pair through the free strand gives the ordinary
diagonal contraction. Cutting a physical edge of a closed diagram
and capping the resulting two ordered ends recovers the closed value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators Classical

variable {F : Type} [Field F] {d c : ℕ} {palette : Palette F d}

namespace PaletteFormalBoundary

end PaletteFormalBoundary

namespace PaletteFlagGadget

variable {gadget : OrderedGadget F d 0}

/-- Carry the palette and colour certificate through one literal closed-edge cut. -/
def cutClosedEdge (cert : PaletteFlagGadget palette gadget)
    (selected : Fin gadget.shape.flag_count) :
    PaletteFlagGadget palette (gadget.cutClosedEdge selected) where
  labels := cert.labels
  supported := cert.supported
  decoded := cert.decoded
  flagColour := gadget.shape.cutEdgeFlagColour selected cert.flagColour
  boundaryColour := fun boundary => Fin.addCases (motive := fun _ => Bool) cert.boundaryColour
    (fun fresh : Fin 2 =>
      if fresh = 0 then !cert.flagColour selected else !cert.flagColour (gadget.shape.pairing selected))
    boundary
  alternating := gadget.shape.cutEdge_alternatingFlagColour gadget.wellFormed selected
    cert.flagColour cert.alternating
  vertexColour := gadget.shape.cutEdge_vertexFlagColour selected cert.flagColour _ cert.vertexColour
  boundaryColour_eq := gadget.shape.cutEdge_boundaryFlagColour selected cert.flagColour
    cert.boundaryColour cert.boundaryColour_eq

/-- The two opened ends are actual exposed ports, in selected/mate order. -/
def cutClosedEdgeBoundary (cert : PaletteFlagGadget palette gadget)
    (plane : gadget.IsComponentwiseOuterPlane) (selected : Fin gadget.shape.flag_count) :
    PaletteFormalBoundary palette
      (Fin.append (cert.cutClosedEdge selected).typedColour (Fin.elim0 : Fin 0 → Bool)) :=
  let cut := cert.cutClosedEdge selected
  let boundary : PaletteFormalBoundary palette cut.typedColour :=
    ⟨gadget.cutClosedEdge selected,
      gadget.cutClosedEdge_isComponentwiseOuterPlane selected plane, cut, rfl⟩
  boundary.relabelColour (by rw [Fin.append_elim0]; rfl)

/-- The boundary obtained by cutting a closed edge has the values of the gadget with that edge cut. -/
@[simp] theorem cutClosedEdgeBoundary_sourceValue (cert : PaletteFlagGadget palette gadget)
    (plane : gadget.IsComponentwiseOuterPlane) (selected : Fin gadget.shape.flag_count)
    (assignment : Fin 2 → Domain d) :
    (cert.cutClosedEdgeBoundary plane selected).sourceValue assignment =
      (gadget.cutClosedEdge selected).evaluate assignment := by
  simp only [cutClosedEdgeBoundary, PaletteFormalBoundary.sourceValue_relabelColour]
  rfl

end PaletteFlagGadget

end SymPlGH.Bridge
