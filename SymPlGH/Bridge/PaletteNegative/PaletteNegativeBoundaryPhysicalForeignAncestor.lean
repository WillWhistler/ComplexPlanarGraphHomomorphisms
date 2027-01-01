module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSelectedForeignConnection
public import SymPlGH.Diagram.ClosedBipartitePorts

/-!
# Original ancestor of a selected foreign port

An inserted gadget uses only source-palette labels. Thus every
foreign vertex selected after an earlier replacement is the image of
a unique surviving foreign host vertex. This module extracts that
ancestor, with its ordered port, from a selected boundary mate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- A later selected foreign vertex in the next host has a unique
predecessor among surviving vertices of the current host. The
gadget-inserted branch is impossible because its labels are base. -/
theorem foreignVertex_predecessor
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (nextVertex : Fin (nextForeignHost P newLeft newRight family
      host hpositive).code.shape.vertexCount)
    (hforeignNext : IsForeignLabel P.palette
      ((nextForeignHost P newLeft newRight family
        host hpositive).code.signatureCode nextVertex)) :
    ∃ old : {vertex : Fin host.code.shape.vertexCount //
        vertex ≠ firstForeignVertex P.palette host.code hpositive},
      host.replaceForeignSurvivorVertex P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        old = nextVertex ∧
      IsForeignLabel P.palette (host.code.signatureCode old.1) := by
  let removed := firstForeignVertex P.palette host.code hpositive
  let hremoved := firstForeignVertex_foreign
    P.palette host.code hpositive
  let e := host.replaceForeignVertexEquiv
    P newLeft newRight family removed hremoved
  cases hpre : e.symm nextVertex with
  | inl survivor =>
      let old := (host.code.shape.survivingVertexEquiv removed).symm survivor
      have hvertex : host.replaceForeignSurvivorVertex
          P newLeft newRight family removed hremoved old =
          nextVertex := by
        change e (Sum.inl (host.code.shape.survivingVertexEquiv
          removed old)) = nextVertex
        rw [(host.code.shape.survivingVertexEquiv removed).apply_symm_apply]
        exact hpre ▸ e.apply_symm_apply nextVertex
      refine ⟨old, hvertex, ?_⟩
      have hlabel := host.replaceForeignSurvivorVertex_label
        P newLeft newRight family removed hremoved old
      rw [hvertex] at hlabel
      exact hlabel ▸ hforeignNext
  | inr gadgetVertex =>
      have hvertex :
          (host.replaceForeignInsertedBaseVertex P newLeft newRight
            family removed hremoved gadgetVertex).1 = nextVertex := by
        change e (Sum.inr gadgetVertex) = nextVertex
        exact hpre ▸ e.apply_symm_apply nextVertex
      have hbase := (host.replaceForeignInsertedBaseVertex
        P newLeft newRight family removed hremoved gadgetVertex).2
      exact False.elim (hbase (hvertex ▸ hforeignNext))

end PhysicalInsertionStage

end SymPlGH.Bridge
