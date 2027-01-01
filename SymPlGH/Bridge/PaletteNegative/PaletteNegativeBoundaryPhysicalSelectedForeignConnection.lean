module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingStageBoundary
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingSurvivors

/-!
# Transporting a later selected foreign port to its own stage

A source right row can be selected only after earlier exceptional rows
have been replaced. The recursive connection records that the same
foreign port survives each earlier step and names its boundary mate
when selected. An initial physical edge to a base variable then
supplies the exact host half of `BaseBoundaryConnection`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- A named source foreign port survives to the selected stage and
there meets the boundary port paired with a named gadget port. This
predicate records physical vertices, not merely matching labels. -/
noncomputable def SelectedGadgetConnection :
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} →
    {ordinal : ℕ} →
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal) →
    (foreign : Fin host.code.shape.vertexCount) →
    Fin (host.code.shape.arity foreign) →
    (new : GadgetVertex P newLeft newRight family stage) →
    Fin (toOrigin P newLeft newRight family stage new).sourceArity →
    Prop
  | host, _, .now hpositive, foreign, foreignPort, new, newPort =>
      ∃ interfacePort : Fin (host.code.shape.arity
          (firstForeignVertex P.palette host.code hpositive)),
        host.code.shape.portFlag foreign foreignPort =
          host.code.shape.portFlag
            (firstForeignVertex P.palette host.code hpositive)
            interfacePort ∧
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
  | host, _, .later hpositive rest, foreign, foreignPort, new, newPort =>
      ∃ hne : foreign ≠
          firstForeignVertex P.palette host.code hpositive,
        SelectedGadgetConnection rest
          (host.replaceForeignSurvivorVertex P newLeft newRight family
            (firstForeignVertex P.palette host.code hpositive)
            (firstForeignVertex_foreign P.palette host.code hpositive)
            ⟨foreign, hne⟩)
          (Fin.cast (host.replaceForeignSurvivorVertex_arity
            P newLeft newRight family
            (firstForeignVertex P.palette host.code hpositive)
            (firstForeignVertex_foreign P.palette host.code hpositive)
            ⟨foreign, hne⟩).symm foreignPort)
          new newPort

/-- The source foreign-to-base edge and its selected gadget boundary
mate form an actual boundary connection at the selected physical
host, regardless of intervening foreign substitutions. -/
theorem selectedGadgetConnection_baseBoundary
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal)
    (foreign : Fin host.code.shape.vertexCount)
    (foreignPort : Fin (host.code.shape.arity foreign))
    (old : PhysicalBaseVertex P newLeft newRight host)
    (oldPort : Fin (host.code.shape.arity old.1))
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family
      stage new).sourceArity)
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag foreign foreignPort) =
      host.code.shape.portFlag old.1 oldPort)
    (hconnection : SelectedGadgetConnection P newLeft newRight
      family stage foreign foreignPort new newPort) :
    BaseBoundaryConnection P newLeft newRight family
      stage old oldPort new newPort := by
  induction stage with
  | now hpositive =>
      obtain ⟨interfacePort, hselected, hgadget⟩ := hconnection
      refine ⟨interfacePort, ?_, hgadget⟩
      rw [← hselected]
      exact hpair
  | later hpositive rest ih =>
      rename_i currentHost ordinal
      obtain ⟨hforeignNe, hrest⟩ := hconnection
      have hbaseNe : old.1 ≠
          firstForeignVertex P.palette currentHost.code hpositive := by
        intro heq
        exact old.2 (heq ▸
          firstForeignVertex_foreign P.palette currentHost.code hpositive)
      let removed := firstForeignVertex P.palette currentHost.code hpositive
      let hforeign := firstForeignVertex_foreign
        P.palette currentHost.code hpositive
      let foreignNext := currentHost.replaceForeignSurvivorVertex
        P newLeft newRight family removed hforeign
        ⟨foreign, hforeignNe⟩
      let foreignPortNext := Fin.cast
        (currentHost.replaceForeignSurvivorVertex_arity
          P newLeft newRight family removed hforeign
          ⟨foreign, hforeignNe⟩).symm foreignPort
      let oldNext := currentHost.replaceForeignBaseVertex
        P newLeft newRight family removed hforeign old
      let oldPortNext := Fin.cast
        (currentHost.replaceForeignBaseVertex_arity
          P newLeft newRight family removed hforeign old).symm oldPort
      have hstep := currentHost.replaceForeignSurvivor_pairing
        P newLeft newRight family removed hforeign
        ⟨foreign, hforeignNe⟩ ⟨old.1, hbaseNe⟩
        foreignPort oldPort hpair
      have hpairNext :
          (nextForeignHost P newLeft newRight family
            currentHost hpositive).code.shape.pairing
            ((nextForeignHost P newLeft newRight family
              currentHost hpositive).code.shape.portFlag
              foreignNext foreignPortNext) =
          (nextForeignHost P newLeft newRight family
            currentHost hpositive).code.shape.portFlag
              oldNext.1 oldPortNext := by
        simpa [nextForeignHost, foreignNext, foreignPortNext,
          oldNext, oldPortNext,
          ClosedPalettePlaneCode.replaceForeignBaseVertex,
          ClosedPalettePlaneCode.replaceForeignSurvivorVertex,
          ClosedPalettePlaneCode.replaceForeignLabelLedger,
          ClosedPalettePlaneCode.replaceForeignVertexLedger,
          OrientedReplacementVertexLedger.survivor] using hstep
      exact ih foreignNext foreignPortNext oldNext oldPortNext
        new newPort hpairNext hrest

/-- The original source incidence edge reaches the selected gadget
port in the final physical code. This composition exposes the exact
final mate without a source-row numbering assumption. -/
theorem selectedGadgetConnection_finalPairing
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family
      host ordinal)
    (foreign : Fin host.code.shape.vertexCount)
    (foreignPort : Fin (host.code.shape.arity foreign))
    (old : PhysicalBaseVertex P newLeft newRight host)
    (oldPort : Fin (host.code.shape.arity old.1))
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family
      stage new).sourceArity)
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag foreign foreignPort) =
      host.code.shape.portFlag old.1 oldPort)
    (hconnection : SelectedGadgetConnection P newLeft newRight
      family stage foreign foreignPort new newPort) :
    let final := eliminateForeignLabels P newLeft newRight family host
    final.final.code.shape.pairing
      (final.final.code.shape.portFlag
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host old)
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family host old).symm oldPort)) =
      (toOrigin P newLeft newRight family stage new).finalFlag
        P newLeft newRight newPort := by
  exact baseBoundaryConnection_finalPairing P newLeft newRight family
    stage old oldPort new newPort
    (selectedGadgetConnection_baseBoundary P newLeft newRight family
      stage foreign foreignPort old oldPort new newPort hpair hconnection)

end PhysicalInsertionStage

end SymPlGH.Bridge
