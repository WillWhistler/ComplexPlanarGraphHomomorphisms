module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalForeignAncestor
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseLeftEquiv
/-!
# A selected physical gadget's exposed boundary port

The substitution interface reverses the gadget's boundary order.
For an actual gadget it is simpler to identify the local paired
boundary first, then recover the corresponding interface port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- One selected gadget port is paired with one of the gadget's
exposed boundary flags. This follows the actual selected stage. -/
noncomputable def SelectedGadgetBoundaryPair :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal) →
    (new : GadgetVertex P newLeft newRight family stage) →
    Fin (toOrigin P newLeft newRight family stage new).sourceArity →
    Prop
  | host, _, .now hpositive, new, newPort =>
      ∃ boundary : Fin ((host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.boundaryCount),
        (host.replacement P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          ).gadget.shape.pairing
            ((host.replacement P newLeft newRight family
              (firstForeignVertex P.palette host.code hpositive)
              (firstForeignVertex_foreign P.palette host.code hpositive)
              ).gadget.shape.boundaryFlag boundary) =
          (host.replacement P newLeft newRight family
            (firstForeignVertex P.palette host.code hpositive)
            (firstForeignVertex_foreign P.palette host.code hpositive)
            ).gadget.shape.portFlag new newPort
  | _, _, .later _ rest, new, newPort =>
      SelectedGadgetBoundaryPair rest new newPort

/-- A selected boundary mate with its current physical interface
port number retained. Earlier replacements keep that port number. -/
noncomputable def SelectedBoundaryMateAtIndex :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal) →
    (new : GadgetVertex P newLeft newRight family stage) →
    Fin (toOrigin P newLeft newRight family stage new).sourceArity →
    ℕ → Prop
  | host, _, .now hpositive, new, newPort, index =>
      ∃ interfacePort : Fin (host.code.shape.arity
          (firstForeignVertex P.palette host.code hpositive)),
        (host.replacement P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          ).gadget.shape.pairing
            ((host.replacement P newLeft newRight family
              (firstForeignVertex P.palette host.code hpositive)
              (firstForeignVertex_foreign P.palette host.code hpositive)
              ).gadget.shape.boundaryFlag
              (Fin.rev (Fin.cast
                (host.replacement P newLeft newRight family
                  (firstForeignVertex P.palette host.code hpositive)
                  (firstForeignVertex_foreign P.palette host.code hpositive)
                  ).interfaceEq.symm interfacePort))) =
          (host.replacement P newLeft newRight family
            (firstForeignVertex P.palette host.code hpositive)
            (firstForeignVertex_foreign P.palette host.code hpositive)
            ).gadget.shape.portFlag new newPort ∧
        interfacePort.val = index
  | _, _, .later _ rest, new, newPort, index =>
      SelectedBoundaryMateAtIndex rest new newPort index

/-- The original foreign host port has the same numeric position as
the interface port selected later, even when several earlier foreign
rows have been removed. -/
theorem selectedBoundaryMateAtIndex_foreignAncestor
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal)
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family
      stage new).sourceArity)
    (index : ℕ)
    (hmate : SelectedBoundaryMateAtIndex P newLeft newRight family
      stage new newPort index) :
    ∃ foreign : Fin host.code.shape.vertexCount,
      ∃ foreignPort : Fin (host.code.shape.arity foreign),
        IsForeignLabel P.palette (host.code.signatureCode foreign) ∧
        SelectedGadgetConnection P newLeft newRight family
          stage foreign foreignPort new newPort ∧
        foreignPort.val = index := by
  induction stage with
  | now hpositive =>
      obtain ⟨interfacePort, hgadget, hindex⟩ := hmate
      exact ⟨firstForeignVertex P.palette _ hpositive,
        interfacePort,
        firstForeignVertex_foreign P.palette _ hpositive,
        ⟨interfacePort, rfl, hgadget⟩, hindex⟩
  | later hpositive rest ih =>
      rename_i currentHost ordinal
      obtain ⟨nextVertex, nextPort, hforeignNext, hnext, hindex⟩ :=
        ih new newPort hmate
      obtain ⟨old, hvertex, hforeignOld⟩ :=
        foreignVertex_predecessor P newLeft newRight family
          currentHost hpositive nextVertex hforeignNext
      subst nextVertex
      rcases old with ⟨oldVertex, hne⟩
      let oldPort : Fin (currentHost.code.shape.arity oldVertex) :=
        Fin.cast (currentHost.replaceForeignSurvivorVertex_arity
          P newLeft newRight family
          (firstForeignVertex P.palette currentHost.code hpositive)
          (firstForeignVertex_foreign P.palette currentHost.code hpositive)
          ⟨oldVertex, hne⟩) nextPort
      refine ⟨oldVertex, oldPort, hforeignOld, ⟨hne, ?_⟩, ?_⟩
      · have hport : Fin.cast
            (currentHost.replaceForeignSurvivorVertex_arity
              P newLeft newRight family
              (firstForeignVertex P.palette currentHost.code hpositive)
              (firstForeignVertex_foreign P.palette currentHost.code hpositive)
              ⟨oldVertex, hne⟩).symm oldPort = nextPort :=
          Fin.ext rfl
        exact hport.symm ▸ hnext
      · exact hindex

end PhysicalInsertionStage

end SymPlGH.Bridge
