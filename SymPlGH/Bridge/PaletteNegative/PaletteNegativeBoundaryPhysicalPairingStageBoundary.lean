module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingInserted
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginCoverage

/-!
# Boundary mates at an arbitrary physical substitution stage

The selected foreign occurrence may follow earlier substitutions.
This recursive predicate records its actual boundary connection to
one original base vertex, transporting that base vertex and port
through every earlier replacement. The theorem carries the paired
edge to the final labelled code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- The selected gadget's boundary port is joined to the original
base vertex's transported physical port. The recursive case records
the exact same claim at the next actual scanner host. -/
noncomputable def BaseBoundaryConnection :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal) →
    (old : PhysicalBaseVertex P newLeft newRight host) →
    Fin (host.code.shape.arity old.1) →
    (new : GadgetVertex P newLeft newRight family stage) →
    Fin (toOrigin P newLeft newRight family stage new).sourceArity →
    Prop
  | host, _, .now hpositive, old, oldPort, new, newPort =>
      ∃ interfacePort : Fin (host.code.shape.arity
          (firstForeignVertex P.palette host.code hpositive)),
        host.code.shape.pairing
          (host.code.shape.portFlag
            (firstForeignVertex P.palette host.code hpositive)
            interfacePort) =
          host.code.shape.portFlag old.1 oldPort ∧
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
            ).gadget.shape.portFlag new newPort
  | host, _, .later hpositive rest, old, oldPort, new, newPort =>
      BaseBoundaryConnection rest
        (host.replaceForeignBaseVertex P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          old)
        (Fin.cast (host.replaceForeignBaseVertex_arity
          P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          old).symm oldPort)
        new newPort

/-- A selected boundary connection survives every earlier and later
substitution as an exact final pairing between the original base
vertex and selected inserted gadget vertex. -/
theorem baseBoundaryConnection_finalPairing
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal)
    (old : PhysicalBaseVertex P newLeft newRight host)
    (oldPort : Fin (host.code.shape.arity old.1))
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family
      stage new).sourceArity)
    (hconnection : BaseBoundaryConnection P newLeft newRight
      family stage old oldPort new newPort) :
    let final := eliminateForeignLabels P newLeft newRight family host
    final.final.code.shape.pairing
      (final.final.code.shape.portFlag
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host old)
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family host old).symm oldPort)) =
      (toOrigin P newLeft newRight family stage new).finalFlag
        P newLeft newRight newPort := by
  induction stage with
  | now hpositive =>
      obtain ⟨interfacePort, hhostFar, hgadgetFar⟩ := hconnection
      simpa only [toOrigin, PhysicalInsertedOrigin.finalFlag,
        PhysicalInsertedOrigin.finalPort,
        PhysicalInsertedOrigin.finalVertex,
        PhysicalInsertedOrigin.sourceArity] using
        (eliminateForeignLabelsBaseInserted_pairing
          P newLeft newRight family _ hpositive
          interfacePort old oldPort new newPort
          hhostFar hgadgetFar)
  | later hpositive rest ih =>
      rename_i currentHost ordinal
      let next := nextForeignHost P newLeft newRight family
        currentHost hpositive
      let oldNext := currentHost.replaceForeignBaseVertex
        P newLeft newRight family
        (firstForeignVertex P.palette currentHost.code hpositive)
        (firstForeignVertex_foreign P.palette currentHost.code hpositive)
        old
      let oldPortNext : Fin (next.code.shape.arity oldNext.1) :=
        Fin.cast (currentHost.replaceForeignBaseVertex_arity
          P newLeft newRight family
          (firstForeignVertex P.palette currentHost.code hpositive)
          (firstForeignVertex_foreign P.palette currentHost.code hpositive)
          old).symm oldPort
      have hrest := ih oldNext oldPortNext new newPort hconnection
      have hcode := eliminateForeignLabels_finalCode_step
        P newLeft newRight family currentHost hpositive
      have hshape :
          (eliminateForeignLabels P newLeft newRight family
            currentHost).final.code.shape =
          (eliminateForeignLabels P newLeft newRight family
            next).final.code.shape :=
        congrArg LabelledCode.shape hcode
      have holdVertex :
          (eliminateForeignLabelsBaseVertex P newLeft newRight
            family currentHost old).val =
          (eliminateForeignLabelsBaseVertex P newLeft newRight
            family next oldNext).val := by
        rw [eliminateForeignLabelsBaseVertex.eq_1]
        simp only [dite_eq_right (Nat.ne_of_gt hpositive), Fin.val_cast]
        rfl
      exact shape_pairing_port_cast hshape
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family next oldNext)
        (toOrigin P newLeft newRight family rest new).finalVertex
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family next oldNext).symm oldPortNext)
        ((toOrigin P newLeft newRight family rest new).finalPort
          P newLeft newRight newPort)
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family currentHost old)
        (toOrigin P newLeft newRight family
          (.later hpositive rest) new).finalVertex
        holdVertex (by rfl)
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family currentHost old).symm oldPort)
        ((toOrigin P newLeft newRight family
          (.later hpositive rest) new).finalPort
          P newLeft newRight newPort)
        rfl rfl hrest

end PhysicalInsertionStage

end SymPlGH.Bridge
